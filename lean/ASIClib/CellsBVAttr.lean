import Lean.Meta.Tactic.Simp.RegisterCommand

/-- The `Cells` rewrites `cells_simp` uses (`ASIClib.Equiv`): a prebuilt simp
set, so a proof with hundreds of goals does not rebuild it for each. -/
register_simp_attr cells_bv

/-- Terminating, core-`BitVec`/`Bool` normalisations (`ASIClib.Equiv`) that
`cone_norm_close` tries before `bv_decide`: complements, bitwise identities,
1-bit `BitVec`/`Bool` bridges, `if`/mux merges. -/
register_simp_attr cells_norm
