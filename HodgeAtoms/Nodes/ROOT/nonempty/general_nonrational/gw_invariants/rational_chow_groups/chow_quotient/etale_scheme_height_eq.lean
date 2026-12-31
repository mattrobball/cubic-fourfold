module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.ResidueDegree

public section

open CategoryTheory AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- An étale morphism of schemes locally of finite type over a field preserves the height of a
point for the specialization order, that is, the dimension of the closure of the point. -/
@[blueprint "etale_scheme_height_eq"]
theorem etaleScheme_height_eq {K : Type u} [Field K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [Etale f] (hf : f ≫ sY = sX) (x : X) :
    @Order.height _ (specializationPreorder Y) (f.base x) =
      @Order.height _ (specializationPreorder X) x := by
  letI : X.Over (Spec (CommRingCat.of K)) := ⟨sX⟩
  letI : Y.Over (Spec (CommRingCat.of K)) := ⟨sY⟩
  haveI : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType sX)
  haveI : LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType sY)
  haveI : f.IsOver (Spec (CommRingCat.of K)) := ⟨hf⟩
  have hfin : f.residueDegree x ≠ 0 := by
    rw [AlgebraicGeometry.Scheme.Hom.residueDegree_ne_zero_iff]
    exact f.finite_residueField x
  exact TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero K f hfin

end HodgeAtoms.Stack
