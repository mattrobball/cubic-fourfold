module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.GeneralLinear
open scoped MonObj

namespace HodgeAtoms.Stack

/-- When a character generates the character group, a point of the diagonalizable group scheme
whose image under the scalar representation of positive rank is trivial is itself trivial. -/
theorem diagonalGroupSchemeHom_scalar_eq_one (R : Type u) [CommRing R] (G : FGCommGrpCat.{u})
    (χ : G) (hχ : Subgroup.closure {χ} = ⊤) (r : ℕ) (hr : 0 < r)
    (T : Over (Spec (CommRingCat.of R)))
    (s : T ⟶ (DiagonalizableGroup.groupScheme R G).X)
    (hs : s ≫ (DiagonalizableGroup.diagonalGroupSchemeHom G (Pi.basisFun R (Fin r))
      (fun _ => χ)).hom.hom = 1) : s = 1 := by
  have hrange : Set.range (fun _ : Fin r => χ) = {χ} := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Set.range_const
  have := DiagonalizableGroup.isClosedImmersion_diagonalGroupSchemeHom (R := R) G
    (Pi.basisFun R (Fin r)) (fun _ => χ) (by rw [hrange, hχ])
  have h := hs.trans (MonObj.one_comp (X := T) (DiagonalizableGroup.diagonalGroupSchemeHom G
    (Pi.basisFun R (Fin r)) (fun _ => χ)).hom.hom).symm
  refine Over.OverMorphism.ext ((cancel_mono (DiagonalizableGroup.diagonalGroupSchemeHom G
    (Pi.basisFun R (Fin r)) (fun _ => χ)).hom.hom.left).1 ?_)
  exact (Over.comp_left _ _).symm.trans ((congrArg Over.Hom.left h).trans
    (Over.comp_left _ _))

end HodgeAtoms.Stack
