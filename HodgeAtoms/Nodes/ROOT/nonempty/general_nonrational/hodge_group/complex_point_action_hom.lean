module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms

/-- The native action of the complex scheme points of the actual selected Hodge subgroup
on the scalar extension of its rational representation, packaged as a monoid homomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom"]
def hodgeGroupComplexPointActionHom (H : Type u) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (D : RationalHodgeStructure H) :
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X) →*
      ((ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H)) := by
  letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
    (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
    ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
  exact (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).toGL.symm.toMonoidHom.comp
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ)
      (n := Module.finrank ℚ H) (A := ℂ)).toMonoidHom.comp
      (CategoryTheory.IsMonHom.monoidHom
        (((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (Offline.hodgeGroup H D).1)).hom)
        ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)))))

end HodgeAtoms

end
