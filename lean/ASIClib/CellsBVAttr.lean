import Lean.Meta.Tactic.Simp.RegisterCommand

/-- The `Cells` rewrites `cells_simp` uses (`ASIClib.Equiv`): a prebuilt simp
set, so a proof with hundreds of goals does not rebuild it for each. -/
register_simp_attr cells_bv
