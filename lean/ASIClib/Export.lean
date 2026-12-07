import ASIClib.Equiv
import Lean.Data.Json
import Lean.Elab.Command
import Lean.Meta.LitValues
import Lean.Meta.Tactic.Simp.Main

set_option autoImplicit false

namespace ASIClib.Export

open Lean Meta Elab Command

private def unsupported {m : Type → Type} [Monad m] [MonadError m] {α : Type}
    (msg : MessageData) : m α :=
  throwError "ASICLIB_EXPORT_UNSUPPORTED: {msg}"

private structure Field where
  name : String
  path : List Name
  width : Nat

private def natValue? (e : Expr) : MetaM (Option Nat) := do
  if let some n := getRawNatValue? e then return some n
  if e.hasFVar then return none
  withTransparency .all do
    let e ← whnf e
    return if e.isConstOf ``Nat.zero then some 0 else getRawNatValue? e

private def bitWidth? (ty : Expr) : MetaM (Option Nat) := do
  let some bv ← whnfUntil ty ``BitVec | return none
  natValue? bv.appArg!

-- The generated aggregate has fields `part0 : StatePart0`, etc. Other nested
-- records in the interface are separate machines and require a cut contract.
private def isPart (parent field child : Name) : Bool :=
  match parent, field, child with
  | .str ns base, .str .anonymous part, .str ns' base' =>
    ns == ns' && part.startsWith "part" && (part.drop 4).toString.toNat?.isSome &&
      base' == base ++ "Part" ++ (part.drop 4).toString
  | _, _, _ => false

private partial def flatten (record : Expr) (path : List Name := []) : MetaM (Array Field) := do
  let ty ← whnf (← inferType record)
  let .const structName _ := ty.getAppFn | unsupported m!"expected a structure, got {← ppExpr ty}"
  let env ← getEnv
  let some info := getStructureInfo? env structName
    | unsupported m!"expected a structure, got {← ppExpr ty}"
  let mut fields := #[]
  for field in info.fieldNames do
    let some proj := getProjFnForField? env structName field
      | unsupported m!"missing projection '{structName}.{field}'"
    let value ← mkAppM proj #[record]
    let fieldTy ← inferType value
    let path := path ++ [proj]
    if let some width ← bitWidth? fieldTy then
      fields := fields.push ⟨field.toString, path, width⟩
    else if !(← isDefEq fieldTy (mkConst ``Unit)) then
      let head := (← whnf fieldTy).getAppFn
      if let .const child _ := head then
        if isPart structName field child && (getStructureInfo? env child).isSome then
          fields := fields ++ (← flatten value path)
          continue
      unsupported m!"unsupported field '{field}' of type {← ppExpr fieldTy}"
  return fields

private def structureFields (ty : Expr) : MetaM (Array Field) := do
  let fields ← withLocalDeclD `record ty fun r => flatten r
  let mut seen : Std.HashSet String := {}
  for f in fields do
    unless f.name.toList.all (fun c => c.toNat > 32 && c.toNat < 127) do
      unsupported m!"invalid Verilog port field '{f.name}'"
    if seen.contains f.name then unsupported m!"duplicate port field '{f.name}'"
    seen := seen.insert f.name
  return fields

private def cellNamespace : Name := `ASIClib.Cells

private def rejectUnsupportedCells (e : Expr) : MetaM Unit := do
  for c in e.getUsedConstants do
    if #[``Cells.div, ``Cells.mod, ``Cells.divfloor, ``Cells.modfloor, ``Cells.pow,
        ``Cells.memRead, ``Cells.memWrite].contains c then
      unsupported m!"cell {c}"

private def cellSimpContext : MetaM Simp.Context := do
  let some ext ← getSimpExtension? `cells_bv | unsupported "missing cells_bv simp set"
  let mut thms ← ext.getTheorems
  for c in #[``Cells.pmux, ``Cells.bmux, ``Cells.demux, ``Cells.reduceXor, ``Cells.reduceXnor,
      ``Cells.parity, ``Cells.lut, ``Cells.sop] do
    thms ← thms.addDeclToUnfold c
  for c in #[``Nat.fold_succ, ``Nat.fold_zero, ``Nat.max_def, ``BitVec.toNat_ofNat,
      ``Bool.true_and, ``Bool.false_and, ``Bool.and_true, ``Bool.and_false,
      ``Bool.true_or, ``Bool.false_or, ``Bool.or_true, ``Bool.or_false,
      ``Bool.not_true, ``Bool.not_false, ``if_true, ``if_false, ``beq_self_eq_true] do
    thms ← thms.addConst c
  Simp.mkContext (config := { zeta := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)

private def initValue (init : Expr) (f : Field) : MetaM Nat := do
  let value ← f.path.foldlM (fun e proj => mkAppM proj #[e]) init
  let e ← mkAppM ``BitVec.toNat #[value]
  rejectUnsupportedCells e
  let some n ← natValue? e | unsupported m!"init field '{f.name}' is not a concrete literal"
  return n % 2 ^ f.width

private inductive Val where
  | wire (name : String) (width : Nat)
  | bool (name : String)
  | unit
  -- The raw map permits the nested inductive without a recursive WF proof.
  | structVal (fields : Std.HashMap.Raw Name Val)
  deriving Inhabited

private structure Signal where
  name : String
  width : Nat

private def Val.signal (v : Val) : MetaM Signal :=
  match v with
  | .wire name width => pure ⟨name, width⟩
  | .bool name => pure ⟨name, 1⟩
  | _ => unsupported "expected a scalar value"

private def Val.field (v : Val) (field : Name) : Option Val := do
  let .structVal fields := v | none
  fields[field]?

private def Val.insert (v : Val) (path : List Name) (leaf : Val) : Val :=
  match path with
  | [] => leaf
  | proj :: rest =>
    let field := Name.mkSimple proj.getString!
    let fields := match v with | .structVal fs => fs | _ => {}
    let child := fields[field]?.getD (.structVal {})
    .structVal (fields.insert field (child.insert rest leaf))

private structure Context where
  ns : Name
  simp : Simp.Context
  simprocs : Simp.SimprocsArray

private structure Netlist where
  wires : Array String := #[]
  shared : Std.HashMap (Nat × String) String := {}
  fvars : Std.HashMap FVarId Val := {}
  exprCache : Std.HashMap Expr Val := {}

private abbrev ExportM := ReaderT Context (StateT Netlist MetaM)

private def range (w : Nat) : String := if w ≤ 1 then "" else s!"[{w - 1}:0] "

private def hex (w n : Nat) : String :=
  s!"{max 1 w}'h{String.ofList (Nat.toDigits 16 (n % 2 ^ w))}"

/-- Name every nonempty intermediate before another operation can size or slice it. -/
private def wire (width : Nat) (rhs : String) : ExportM Signal := do
  if width == 0 then return ⟨hex 0 0, 0⟩
  if let some name := (← get).shared[(width, rhs)]? then return ⟨name, width⟩
  let name := s!"_w{(← get).wires.size}"
  modify fun s => { s with
    wires := s.wires.push s!"  wire {range width}{name} = {rhs};"
    shared := s.shared.insert (width, rhs) name }
  return ⟨name, width⟩

private def literal (w n : Nat) : ExportM Signal := wire w (hex w n)
private def boolWire (rhs : String) : ExportM Val := return .bool (← wire 1 rhs).name
private def Signal.toVal (s : Signal) : Val := .wire s.name s.width

private partial def muxVal (sel : String) (yes no : Val) : ExportM Val := do
  match yes, no with
  | .unit, .unit => return .unit
  | .structVal xs, .structVal ys =>
    let mut fields := {}
    for (field, x) in xs.toList do
      let y := ys[field]?.getD .unit
      fields := fields.insert field (← muxVal sel x y)
    for (field, y) in ys.toList do
      unless xs.contains field do
        fields := fields.insert field (← muxVal sel .unit y)
    return .structVal fields
  | .bool x, .bool y => boolWire s!"{sel} ? {x} : {y}"
  | .wire x w, .wire y v => return (← wire (max w v) s!"{sel} ? {x} : {y}").toVal
  | _, _ => unsupported "incompatible conditional branches"

private def Signal.bit (a : Signal) (i : Nat) : String :=
  if i ≥ a.width then hex 1 0
  else if a.width == 1 then a.name else s!"{a.name}[{i}]"

private def resize (a : Signal) (w : Nat) (signed := false) : ExportM Signal := do
  if a.width == w then return a
  if a.width == 0 || w == 0 then return ← literal w 0
  if w < a.width then
    return ← wire w (if w == 1 then a.bit 0 else s!"{a.name}[{w - 1}:0]")
  let fill := if signed then "{" ++ toString (w - a.width) ++ "{" ++ a.bit (a.width - 1) ++ "}}"
    else hex (w - a.width) 0
  wire w ("{" ++ fill ++ ", " ++ a.name ++ "}")

private def natOp (op : String) (a b : Signal) : ExportM Signal := do
  match op with
  | "+" => wire (max a.width b.width + 1) s!"{a.name} + {b.name}"
  | "*" => wire (a.width + b.width) s!"{a.name} * {b.name}"
  | _ => wire a.width s!"({a.name} >= {b.name}) ? ({a.name} - {b.name}) : {hex a.width 0}"

private def bitOp? (fn : Name) : Option String :=
  if #[``HAdd.hAdd, ``BitVec.add, ``Nat.add].contains fn then some "+"
  else if #[``HSub.hSub, ``BitVec.sub, ``Nat.sub].contains fn then some "-"
  else if #[``HMul.hMul, ``BitVec.mul, ``Nat.mul].contains fn then some "*"
  else if #[``HAnd.hAnd, ``BitVec.and, ``Bool.and, ``And].contains fn then some "&"
  else if #[``HOr.hOr, ``BitVec.or, ``Bool.or, ``Or].contains fn then some "|"
  else if #[``HXor.hXor, ``BitVec.xor, ``Bool.xor].contains fn then some "^"
  else none

private def widthOf (e : Expr) : MetaM Nat := do
  let ty ← inferType e
  let some w ← bitWidth? ty | unsupported m!"expected a concrete BitVec width in {← ppExpr ty}"
  return w

-- Overloaded syntax may use a caller-supplied typeclass instance. Check its
-- meaning against the core operation before emitting a Verilog operator.
private def requireBuiltin (e : Expr) (decl : Name) (args : Array Expr) : MetaM Unit := do
  let standard ← try isDefEq e (← mkAppM decl args) catch _ => pure false
  unless standard do unsupported m!"nonstandard operation in {← ppExpr e}"

private def requireBuiltinBEq (e ty inst : Expr) : MetaM Unit := do
  let ty ← whnf ty
  let decEq ← if ty.isConstOf ``Nat then pure (mkConst ``instDecidableEqNat)
    else if ty.isConstOf ``Bool then pure (mkConst ``instDecidableEqBool)
    else if ty.isAppOfArity ``BitVec 1 then pure (mkApp (mkConst ``instDecidableEqBitVec) ty.appArg!)
    else unsupported m!"equality on {← ppExpr ty}"
  let expected := mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) ty decEq
  unless ← isDefEq inst expected do unsupported m!"nonstandard equality in {← ppExpr e}"

private def project (record : Val) (field : Name) (e : Expr) : MetaM Val := do
  if let some value := record.field field then return value
  if ← isDefEq (← inferType e) (mkConst ``Unit) then return .unit
  unsupported m!"cannot project '{field}' in {← ppExpr e}"

private partial def translate (e : Expr) : ExportM Val := do
  -- Local declarations have fresh FVarIds and their Val bindings never change.
  -- In particular, a chunk application can be shared by all its projections.
  if let some v := (← get).exprCache[e]? then return v
  let v ← translateExpr e
  modify fun s => { s with exprCache := s.exprCache.insert e v }
  return v
where
  bind (name : Name) (ty : Expr) (v : Val) (k : Expr → ExportM Val) : ExportM Val :=
    withLocalDeclD name ty fun fv => do
      modify fun s => { s with fvars := s.fvars.insert fv.fvarId! v }
      k fv

  applyFn (f : Expr) (args : Array Expr) (i : Nat) : ExportM Val := do
    if i == args.size then return ← translate f
    match f.consumeMData with
    | .lam name ty body _ =>
      let v ← translate args[i]!
      bind name ty v fun fv => applyFn (body.instantiate1 fv) args (i + 1)
    | .letE name ty val body _ =>
      let v ← translate val
      bind name ty v fun fv => applyFn (body.instantiate1 fv) args i
    | f => translate (mkAppN f (args.extract i args.size))

  branch (e : Expr) : ExportM Val := do
    let .lam name ty body _ := e.consumeMData
      | unsupported m!"expected a dependent branch lambda in {← ppExpr e}"
    withLocalDeclD name ty fun fv => translate (body.instantiate1 fv)

  translateExpr (e : Expr) : ExportM Val := do
    match e with
    | .fvar id =>
      let some v := (← get).fvars[id]? | unsupported m!"unbound variable {← ppExpr e}"
      return v
    | .mdata _ b => return ← translate b
    | .letE name ty val body _ =>
      let v ← translate val
      return ← bind name ty v fun fv => translate (body.instantiate1 fv)
    | .proj structName idx record =>
      let fields := getStructureFields (← getEnv) structName
      let some field := fields[idx]? | unsupported m!"invalid projection in {← ppExpr e}"
      return ← project (← translate record) field e
    | _ => pure ()
    if let some n := getRawNatValue? e then return (← literal (n.log2 + 1) n).toVal
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then return ← applyFn f args 0
    let .const fn lvls := f | unsupported m!"expression {← ppExpr e}"
    let env ← getEnv
    if fn == ``Unit.unit || fn == ``PUnit.unit then return .unit
    if let some proj ← getProjectionFnInfo? fn then
      if args.size == proj.numParams + 1 then
        if let some (.ctorInfo ctor) := env.find? proj.ctorName then
          unless isClass env ctor.induct do
            if let some field := (getStructureFields env ctor.induct)[proj.i]? then
              return ← project (← translate args[proj.numParams]!) field e
    if let some (.ctorInfo ctor) := env.find? fn then
      if let some info := getStructureInfo? env ctor.induct then
        if args.size == ctor.numParams + ctor.numFields && info.fieldNames.size == ctor.numFields then
          let mut fields := {}
          for i in [:ctor.numFields] do
            fields := fields.insert info.fieldNames[i]! (← translate args[ctor.numParams + i]!)
          return .structVal fields
    if (← read).ns.isPrefixOf fn && !cellNamespace.isPrefixOf fn then
      if let some (.defnInfo defn) := env.find? fn then
        return ← applyFn (defn.value.instantiateLevelParams defn.levelParams lvls) args 0
    if cellNamespace.isPrefixOf fn then
      rejectUnsupportedCells e
      let ctx ← read
      let (r, _) ← simp e ctx.simp (simprocs := ctx.simprocs)
      if r.expr.getUsedConstants.any (cellNamespace.isPrefixOf ·) then
        unsupported m!"remaining Cells operation in {← ppExpr r.expr}"
      return ← translate r.expr
    translateCore fn args e

  translateCore (fn : Name) (args : Array Expr) (e : Expr) : ExportM Val := do
    let a := args[args.size - 2]?.getD e
    let b := args.back?.getD e
    let asSignal := fun (x : Expr) => do Val.signal (← translate x)
    if #[``Bool.true, ``Bool.false, ``True, ``False].contains fn then
      return .bool (hex 1 (if fn == ``Bool.true || fn == ``True then 1 else 0))
    if fn == ``Nat.zero then return (← literal 1 0).toVal
    if fn == ``BitVec.zero || fn == ``BitVec.allOnes then
      let w ← widthOf e
      return (← literal w (if fn == ``BitVec.zero then 0 else 2 ^ w - 1)).toVal
    if fn == ``OfNat.ofNat then
      if (← whnf (← inferType e)).isConstOf ``Nat then
        let some n ← natValue? e | unsupported m!"nonliteral Nat in {← ppExpr e}"
        return (← literal (n.log2 + 1) n).toVal
      let w ← widthOf e
      let value ← mkAppM ``BitVec.toNat #[e]
      let some n ← natValue? value | unsupported m!"nonliteral BitVec in {← ppExpr e}"
      return (← literal w n).toVal
    if #[``BitVec.ofNat, ``BitVec.ofNatLT, ``BitVec.ofBool, ``BitVec.setWidth,
        ``BitVec.setWidth', ``BitVec.zeroExtend, ``BitVec.signExtend].contains fn then
      let value := if fn == ``BitVec.ofNatLT then a else b
      return (← resize (← asSignal value) (← widthOf e) (fn == ``BitVec.signExtend)).toVal
    if fn == ``BitVec.toNat then return (← asSignal b).toVal
    if fn == ``BitVec.append || fn == ``HAppend.hAppend then
      if fn == ``HAppend.hAppend then requireBuiltin e ``BitVec.append #[a, b]
      let x ← asSignal a
      let y ← asSignal b
      if x.width == 0 then return y.toVal
      if y.width == 0 then return x.toVal
      return (← wire (x.width + y.width) ("{" ++ x.name ++ ", " ++ y.name ++ "}")).toVal
    if fn == ``BitVec.extractLsb' then
      let x ← asSignal b
      let w ← widthOf e
      let start := args[args.size - 3]!
      if let some n ← natValue? start then
        if w == 0 || n ≥ x.width then return (← literal w 0).toVal
        let take := min w (x.width - n)
        let slice := if take == 1 then x.bit n else s!"{x.name}[{n + take - 1}:{n}]"
        return (← resize (← wire take slice) w).toVal
      let k ← asSignal start
      let shifted ← wire x.width s!"{x.name} >> {k.name}"
      return (← resize shifted w).toVal
    if fn == ``BitVec.getLsbD || fn == ``Nat.testBit then
      let x ← asSignal a
      if let some n ← natValue? b then return ← boolWire (x.bit n)
      let k ← asSignal b
      let shifted ← wire x.width s!"{x.name} >> {k.name}"
      return ← boolWire (shifted.bit 0)
    if fn == ``BitVec.msb then
      let x ← asSignal b
      return ← boolWire (x.bit (x.width - 1))
    if #[``HShiftLeft.hShiftLeft, ``BitVec.shiftLeft,
        ``HShiftRight.hShiftRight, ``BitVec.ushiftRight,
        ``BitVec.sshiftRight, ``BitVec.sshiftRight'].contains fn then
      let left := fn == ``HShiftLeft.hShiftLeft || fn == ``BitVec.shiftLeft
      if fn == ``HShiftLeft.hShiftLeft || fn == ``HShiftRight.hShiftRight then
        let amount ← if (← whnf (← inferType b)).isConstOf ``Nat then pure b
          else mkAppM ``BitVec.toNat #[b]
        requireBuiltin e (if left then ``BitVec.shiftLeft else ``BitVec.ushiftRight) #[a, amount]
      let x ← asSignal a
      let k ← asSignal b
      let w ← widthOf e
      let op := if left then "<<" else ">>"
      let shifted ← wire w s!"{x.name} {op} {k.name}"
      if w != 0 && (fn == ``BitVec.sshiftRight || fn == ``BitVec.sshiftRight') then
        let inv ← wire w s!"~{x.name}"
        let invShifted ← wire w s!"{inv.name} >> {k.name}"
        return (← wire w s!"{x.bit (w - 1)} ? ~{invShifted.name} : {shifted.name}").toVal
      return shifted.toVal
    if let some op := bitOp? fn then
      let ty ← whnf (← inferType e)
      let nat := ty.isConstOf ``Nat
      let builtin := match fn with
        | ``HAdd.hAdd => if nat then ``Nat.add else ``BitVec.add
        | ``HSub.hSub => if nat then ``Nat.sub else ``BitVec.sub
        | ``HMul.hMul => if nat then ``Nat.mul else ``BitVec.mul
        | ``HAnd.hAnd => ``BitVec.and
        | ``HOr.hOr => ``BitVec.or
        | ``HXor.hXor => ``BitVec.xor
        | _ => fn
      if builtin != fn then requireBuiltin e builtin #[a, b]
      let x ← asSignal a
      let y ← asSignal b
      if nat then return (← natOp op x y).toVal
      if ty.isConstOf ``Bool || fn == ``And || fn == ``Or then
        return ← boolWire s!"{x.name} {op} {y.name}"
      return (← wire (← widthOf e) s!"{x.name} {op} {y.name}").toVal
    if #[``Complement.complement, ``BitVec.not, ``Neg.neg, ``BitVec.neg,
        ``Bool.not, ``Not].contains fn then
      if fn == ``Complement.complement then requireBuiltin e ``BitVec.not #[b]
      if fn == ``Neg.neg then requireBuiltin e ``BitVec.neg #[b]
      let x ← asSignal b
      if fn == ``Bool.not || fn == ``Not then return ← boolWire s!"~{x.name}"
      let op := if fn == ``Neg.neg || fn == ``BitVec.neg then "-" else "~"
      return (← wire (← widthOf e) s!"{op}{x.name}").toVal
    if #[``Eq, ``BEq.beq, ``bne, ``BitVec.ult, ``BitVec.ule,
        ``BitVec.slt, ``BitVec.sle].contains fn then
      if fn == ``BEq.beq || fn == ``bne then requireBuiltinBEq e args[0]! args[1]!
      let x ← asSignal a
      let y ← asSignal b
      let op := if fn == ``bne then "!="
        else if fn == ``BitVec.ult || fn == ``BitVec.slt then "<"
        else if fn == ``BitVec.ule || fn == ``BitVec.sle then "<=" else "=="
      -- Unsigned operands are zero-extended by Verilog to their common width.
      -- In particular, a Nat literal wider than toNat's source never wraps.
      if (fn == ``BitVec.slt || fn == ``BitVec.sle) && x.width != 0 then
        return ← boolWire s!"$signed({x.name}) {op} $signed({y.name})"
      return ← boolWire s!"{x.name} {op} {y.name}"
    if fn == ``Decidable.decide then return ← translate a
    if #[``ite, ``dite, ``cond].contains fn then
      let c ← asSignal args[1]!
      let yes ← if fn == ``dite then branch a else translate a
      let no ← if fn == ``dite then branch b else translate b
      return ← muxVal c.name yes no
    if !e.hasFVar && (← whnf (← inferType e)).isConstOf ``Nat then
      if let some n ← natValue? e then return (← literal (n.log2 + 1) n).toVal
    unsupported m!"expression {← ppExpr e}"

private def portName (portPrefix : String) (f : Field) : String :=
  let name := portPrefix ++ f.name
  if name.toList.all (fun c => c.isAlphanum || c == '_' || c == '$') then name
  else "\\" ++ name ++ " "

private def inputRecord (portPrefix : String) (fields : Array Field) : Val :=
  fields.foldl (init := .structVal {}) fun v f =>
    -- Verilog has no zero-width nets. Keep the port name with one dummy bit.
    let name := if f.width == 0 then hex 0 0 else portName portPrefix f
    v.insert f.path (.wire name f.width)

private def assignments (portPrefix : String) (fields : Array Field) (v : Val) : MetaM (Array String) :=
  fields.mapM fun f => do
    let some v := f.path.foldlM (m := Option) (fun v proj => v.field (Name.mkSimple proj.getString!)) v
      | unsupported m!"missing result field '{f.name}'"
    let signal ← v.signal
    unless signal.width == f.width do unsupported m!"wrong width for result field '{f.name}'"
    return s!"  assign {portName portPrefix f} = {signal.name};"

private def fieldJson (f : Field) (init : Option Nat := none) : Json :=
  Json.mkObj ([ ("name", toJson f.name), ("width", toJson f.width) ] ++
    (init.toList.map fun n => ("init", toJson n)))

private def exportRtl (ns : Name) : MetaM (String × Json × MessageData) := do
  let required := fun (suffix : Name) => do
    let name := ns ++ suffix
    unless (← getEnv).contains name do unsupported m!"missing declaration '{name}'"
    pure (mkConst name)
  let inputTy ← required `Input
  let stateTy ← required `State
  let outputTy ← required `Output
  let next ← required `next
  let out ← required `out
  let init ← required `init
  let checkType := fun (e ty : Expr) => do
    let actual ← inferType e
    unless ← isDefEq actual ty do
      unsupported m!"'{e}' has type {← ppExpr actual}, expected {← ppExpr ty}"
  let stepType := fun result => mkForall `s .default stateTy (mkForall `i .default inputTy result)
  checkType next (stepType stateTy)
  checkType out (stepType outputTy)
  checkType init stateTy
  let inputs ← structureFields inputTy
  let states ← structureFields stateTy
  let outputs ← structureFields outputTy
  let hasProp := (← getEnv).contains (ns ++ `prop)
  let hasAssm := (← getEnv).contains (ns ++ `assm)
  let simp ← cellSimpContext
  let simprocs ← Simp.getSimprocs
  let (assigns, netlist) ← withLocalDeclD `s stateTy fun s => withLocalDeclD `i inputTy fun i => do
    let fvars := ({} : Std.HashMap FVarId Val)
      |>.insert s.fvarId! (inputRecord "st_" states)
      |>.insert i.fvarId! (inputRecord "in_" inputs)
    let action : ExportM (Array String) := do
      let nxt ← translate (mkApp2 next s i)
      let result ← translate (mkApp2 out s i)
      let mut assigns := (← assignments "out_" outputs result) ++ (← assignments "nxt_" states nxt)
      for (present, suffix, port) in #[(hasProp, `prop, "prop_ok"), (hasAssm, `assm, "assm_ok")] do
        if present then
          let predicate := mkConst (ns ++ suffix)
          checkType predicate (stepType (mkConst ``Bool))
          let .bool value ← translate (mkApp2 predicate s i)
            | unsupported m!"'{ns ++ suffix}' must return a Boolean"
          assigns := assigns.push s!"  assign {port} = {value};"
      return assigns
    (action.run ⟨ns, simp, #[simprocs]⟩).run { fvars }
  let ports := fun (dir portPrefix : String) (fields : Array Field) =>
    fields.map fun f => s!"  {dir} {range f.width}{portName portPrefix f}"
  let mut decls := ports "input" "in_" inputs ++ ports "input" "st_" states ++
    ports "output" "out_" outputs ++ ports "output" "nxt_" states
  if hasProp then decls := decls.push "  output prop_ok"
  if hasAssm then decls := decls.push "  output assm_ok"
  let header := if decls.isEmpty then "module asiclib_lean_comb();"
    else "module asiclib_lean_comb(\n" ++ ",\n".intercalate decls.toList ++ "\n);"
  let verilog := "\n".intercalate ([header] ++ netlist.wires.toList ++ assigns.toList ++ ["endmodule", ""])
  let stateJson ← states.mapM fun f => do pure (fieldJson f (some (← initValue init f)))
  let metadata := Json.mkObj [
    ("namespace", toJson ns.toString), ("module", toJson "asiclib_lean_comb"),
    ("inputs", toJson (inputs.map fun f => fieldJson f)), ("states", toJson stateJson),
    ("outputs", toJson (outputs.map fun f => fieldJson f)),
    ("has_prop", toJson hasProp), ("has_assm", toJson hasAssm)]
  return (verilog, metadata, m!"ASICLIB_EXPORT_OK {ns} inputs={inputs.size} states={states.size} outputs={outputs.size} prop={hasProp} assm={hasAssm} wires={netlist.wires.size}")

syntax (name := asiclibExportRtl) "#asiclib_export_rtl " ident str str : command

elab_rules : command
  | `(#asiclib_export_rtl $ns:ident $rtl:str $metadata:str) => do
    let (verilog, json, message) ← liftTermElabM (exportRtl ns.getId)
    IO.FS.writeFile rtl.getString verilog
    IO.FS.writeFile metadata.getString (json.pretty ++ "\n")
    logInfo message

end ASIClib.Export
