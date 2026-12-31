module


public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FixedSubmodule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory TensorProduct

universe u

namespace HodgeAtoms.Offline


/-- Membership is exactly invariance under every complex point of this same native
Hodge group action. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace_mem"]
theorem mem_hodgeGroupComplexFixedSubspace_iff
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (x : ℂ ⊗[ℚ] H) :
    x ∈ hodgeGroupComplexFixedSubspace H D ↔
      ∀ g : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (hodgeGroup H D).1)).X),
        HodgeAtoms.hodgeGroupComplexPointActionHom H D g x = x := by
  simp [hodgeGroupComplexFixedSubspace, LinearMap.mem_fixedSubmodule_iff]

end HodgeAtoms.Offline

end
