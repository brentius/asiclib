import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import Lean.Elab.Frontend

/-!
# Persistent Lean worker for ASIClib

Imports `ASIClib` once at startup and serves JSON-line elaboration / checking /
differential-test requests over stdin/stdout, eliminating the multi-second cold
`.olean` import cost on every proof, export, reset check, spec check, and
differential test.
-/

set_option autoImplicit false

namespace ASIClib.Worker

open Lean

private structure CheckReq where
  file : String
  source : String
  module_name : Option String
  warning_as_error : Option Bool
  olean_out : Option String
  extra_imports : Option (Array String)
  extra_search_paths : Option (Array String)
  deriving FromJson

private structure ChainStep where
  file : String
  source : String
  module_name : String
  warning_as_error : Option Bool
  olean_out : Option String
  deriving FromJson

private structure ChainReq where
  steps : Array ChainStep
  extra_imports : Option (Array String)
  deriving FromJson

private structure FanoutReq where
  base : ChainStep
  children : Array ChainStep
  deriving FromJson

private structure EvalStrReq where
  file : String
  source : String
  module_name : Option String
  fn_name : String
  input : String
  extra_imports : Option (Array String)
  deriving FromJson

private def parseModuleName (s : String) : Name :=
  let parts := s.splitOn "." |>.filter (!·.isEmpty)
  parts.foldl (init := Name.anonymous) fun acc p => Name.str acc p

private def formatMessages (msgs : MessageLog) (warningAsError : Bool) : IO (Bool × String) := do
  let mut hasErr := msgs.hasErrors
  let mut parts : Array String := #[]
  for msg in msgs.toList do
    if msg.severity == .error then
      hasErr := true
    else if warningAsError && msg.severity == .warning then
      hasErr := true
    parts := parts.push (← msg.toString)
  -- Message.toString already adds a trailing newline to each diagnostic.
  return (hasErr, "".intercalate parts.toList)

private def runOnEnv (baseEnv : Environment) (file source moduleName : String)
    (warningAsError : Bool) (oleanOut : Option String) : IO (Bool × String × Environment) := do
  let env0 := baseEnv.setMainModule (parseModuleName moduleName)
  let opts := Lean.warningAsError.set {} warningAsError
  let (printed, (env1, msgs)) ← IO.FS.withIsolatedStreams <|
    Elab.process source env0 opts (some file)
  let (hasErr, diagnostics) ← formatMessages msgs warningAsError
  if !hasErr then
    if let some path := oleanOut then
      if let some parent := (System.FilePath.mk path).parent then
        IO.FS.createDirAll parent
      writeModule env1 path
  let out := if printed.isEmpty || printed.endsWith "\n" || diagnostics.isEmpty then
    printed ++ diagnostics
  else
    printed ++ "\n" ++ diagnostics
  return (!hasErr, out, env1)

private unsafe def loadExtraEnv (baseEnv : Environment) (extraImports : Array String) : IO Environment := do
  if extraImports.isEmpty then return baseEnv
  let imps := #[{ module := `ASIClib }] ++ extraImports.map fun imp =>
    { module := parseModuleName imp : Import }
  -- Lean resets this flag after each import, including the one at startup.
  enableInitializersExecution
  let (_, env) ← IO.FS.withIsolatedStreams <|
    importModules imps {} (trustLevel := 0) (loadExts := true)
  return env

private unsafe def evalStringFn (env : Environment) (fnName : String) (input : String) :
    Except String String := do
  let name := parseModuleName fnName
  let some info := env.find? name | throw s!"unknown declaration '{fnName}'"
  let .forallE _ domain body _ := info.type | throw s!"'{fnName}' must have type String → String"
  unless domain.isConstOf ``String && body.isConstOf ``String do
    throw s!"'{fnName}' must have type String → String"
  let f ← env.evalConst (String → String) {} name (checkMeta := false)
  return f input

private unsafe def handleLine (baseEnv : Environment) (baseSearchPath : SearchPath)
    (line : String) : IO (Option Json) := do
  let req ← match Json.parse line with
    | .ok j => pure j
    | .error e =>
      return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"invalid JSON: {e}")]
  let op := (req.getObjValAs? String "op").toOption.getD ""
  if op == "quit" then
    return none
  if op == "ping" then
    return some <| Json.mkObj [("ok", toJson true)]
  if op == "check" then
    match fromJson? (α := CheckReq) req with
    | .error e =>
      return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"bad check req: {e}")]
    | .ok r =>
      let extraPaths := (r.extra_search_paths.getD #[]).toList.map System.FilePath.mk
      searchPathRef.set (extraPaths ++ baseSearchPath)
      try
        let env ← loadExtraEnv baseEnv (r.extra_imports.getD #[])
        let (ok, out, _) ← runOnEnv env r.file r.source (r.module_name.getD "ASIClibJob")
          (r.warning_as_error.getD false) r.olean_out
        return some <| Json.mkObj [("ok", toJson ok), ("output", toJson out)]
      finally
        searchPathRef.set baseSearchPath
  if op == "check_chain" then
    match fromJson? (α := ChainReq) req with
    | .error e =>
      return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"bad chain req: {e}")]
    | .ok r =>
      let mut env ← loadExtraEnv baseEnv (r.extra_imports.getD #[])
      let mut outputs : Array String := #[]
      let mut failedStep : Int := -1
      let mut ok := true
      for step in r.steps do
        let (stepOk, out, env') ← try
          runOnEnv env step.file step.source step.module_name (step.warning_as_error.getD false) step.olean_out
        catch e =>
          pure (false, e.toString, env)
        if !stepOk then
          ok := false
          failedStep := outputs.size
          outputs := outputs.push out
          break
        outputs := outputs.push out
        env := env'
      return some <| Json.mkObj [
        ("ok", toJson ok),
        ("failed_step", toJson failedStep),
        ("outputs", toJson outputs),
      ]
  if op == "check_fanout" then
    match fromJson? (α := FanoutReq) req with
    | .error e =>
      return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"bad fanout req: {e}")]
    | .ok r =>
      let (baseOk, baseOut, env1) ←
        try
          runOnEnv baseEnv r.base.file r.base.source r.base.module_name
            (r.base.warning_as_error.getD false) r.base.olean_out
        catch e =>
          pure (false, e.toString, baseEnv)
      if !baseOk then
        return some <| Json.mkObj [
          ("ok", toJson false),
          ("base_ok", toJson false),
          ("base_output", toJson baseOut),
          ("results", toJson (#[] : Array Json)),
        ]
      let mut results : Array Json := #[]
      for child in r.children do
        let (childOk, childOut) ←
          try
            let (cOk, cOut, _) ← runOnEnv env1 child.file child.source child.module_name
              (child.warning_as_error.getD false) child.olean_out
            pure (cOk, cOut)
          catch e =>
            pure (false, e.toString)
        results := results.push <| Json.mkObj [("ok", toJson childOk), ("output", toJson childOut)]
      return some <| Json.mkObj [
        ("ok", toJson true),
        ("base_ok", toJson true),
        ("base_output", toJson baseOut),
        ("results", toJson results),
      ]
  if op == "eval_str" then
    match fromJson? (α := EvalStrReq) req with
    | .error e =>
      return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"bad eval_str req: {e}")]
    | .ok r =>
      let env ← loadExtraEnv baseEnv (r.extra_imports.getD #[])
      let (ok, out, env1) ← runOnEnv env r.file r.source (r.module_name.getD "ASIClibDiffTest") false none
      if !ok then
        return some <| Json.mkObj [("ok", toJson false), ("output", toJson out)]
      match evalStringFn env1 r.fn_name r.input with
      | .ok result =>
        return some <| Json.mkObj [("ok", toJson true), ("result", toJson result), ("output", toJson out)]
      | .error e =>
        return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"eval failed: {e}\n{out}")]
  return some <| Json.mkObj [("ok", toJson false), ("output", toJson s!"unknown op: {op}")]

unsafe def runMain : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let baseSearchPath ← searchPathRef.get
  let baseEnv ← importModules #[{ module := `ASIClib }] {} (trustLevel := 0) (loadExts := true)
  let stdout ← IO.getStdout
  let stdin ← IO.getStdin
  stdout.putStrLn (Json.mkObj [("ready", toJson true)]).compress
  stdout.flush
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let resp? ←
      try
        handleLine baseEnv baseSearchPath trimmed
      catch e =>
        pure (some <| Json.mkObj [("ok", toJson false), ("output", toJson e.toString)])
    match resp? with
    | none => break
    | some resp =>
      stdout.putStrLn resp.compress
      stdout.flush

end ASIClib.Worker

unsafe def main : IO Unit := ASIClib.Worker.runMain
