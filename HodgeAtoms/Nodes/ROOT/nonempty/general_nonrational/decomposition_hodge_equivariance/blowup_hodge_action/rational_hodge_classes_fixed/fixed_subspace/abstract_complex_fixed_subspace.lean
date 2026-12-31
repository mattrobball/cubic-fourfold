module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import Mathlib.LinearAlgebra.FixedSubmodule

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory TensorProduct

universe u

namespace HodgeAtoms.Offline

/-- The complexification fixed by every complex scheme point of the native Hodge
group attached to the existing rational Hodge structure `D`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace"]
def hodgeGroupComplexFixedSubspace (H : Type u) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (D : RationalHodgeStructure H) :
    Submodule ℂ (ℂ ⊗[ℚ] H) :=
  ⨅ g : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (hodgeGroup H D).1)).X),
    (HodgeAtoms.hodgeGroupComplexPointActionHom H D g).toLinearMap.fixedSubmodule


end HodgeAtoms.Offline

end
