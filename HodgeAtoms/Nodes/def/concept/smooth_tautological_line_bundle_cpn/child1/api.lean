module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1
import all HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1
public section

open Bundle
open scoped Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The pretrivialization chosen at `b` sends a point of the total space to its base point
together with the coordinate at the chosen affine chart index. -/
theorem tautologicalPrebundleCPn_pretrivializationAt_apply (n : ℕ)
    (b : Projectivization ℂ (Fin (n + 1) → ℂ))
    (x : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule)) :
    (tautologicalPrebundleCPn n).pretrivializationAt b x =
      (x.proj, (x.snd : Fin (n + 1) → ℂ)
        (Projectivization.exists_mem_affineOpen b).choose) := by
  rfl

end HodgeAtoms.TautologicalLineBundleCPn
