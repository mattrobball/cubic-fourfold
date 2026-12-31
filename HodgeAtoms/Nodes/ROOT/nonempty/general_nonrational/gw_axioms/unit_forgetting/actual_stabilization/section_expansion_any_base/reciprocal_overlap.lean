module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas

public section

open TauCeti Polynomial

namespace HodgeAtoms.Stack

universe u

variable {A : Type u} [CommRing A]

/-- Reciprocal overlap of the two charts of the standard node fibration: inverting the
second node coordinate `y` (with `x * y = a`) identifies with inverting the polynomial
variable `u`, sending `x` to `a * u` and `y` to the inverse of `u`. At `a = 0` this is the
gluing of the two affine lines of the exceptional projective line of the extra-mark
modification at a collision of sections. -/
theorem nodeCoordOneAwayReciprocalEquiv (a : A) :
    ∃ e : Localization.Away (NodeAlgebra.coord a 1) ≃ₐ[A]
        Localization.Away (Polynomial.X : Polynomial A),
      e (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)) =
        algebraMap A _ a * algebraMap (Polynomial A) _ Polynomial.X ∧
      e (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1)) =
        IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
  have hxy : (algebraMap A (Localization.Away (Polynomial.X : Polynomial A)) a *
        algebraMap (Polynomial A) _ Polynomial.X) *
        IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) =
      algebraMap A (Localization.Away (Polynomial.X : Polynomial A)) a := by
    rw [mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  let f0 : NodeAlgebra A a →ₐ[A] Localization.Away (Polynomial.X : Polynomial A) :=
    NodeAlgebra.lift a
      (algebraMap A _ a * algebraMap (Polynomial A) _ Polynomial.X)
      (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) hxy
  have hf0_unit : IsUnit (f0 (NodeAlgebra.coord a 1)) := by
    simp only [f0, NodeAlgebra.lift_coord_one]
    exact IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial A))
  let f : Localization.Away (NodeAlgebra.coord a 1) →ₐ[A]
      Localization.Away (Polynomial.X : Polynomial A) :=
    IsLocalization.Away.liftAlgHom (NodeAlgebra.coord a 1) hf0_unit
  let g0 : Polynomial A →ₐ[A] Localization.Away (NodeAlgebra.coord a 1) :=
    Polynomial.aeval (IsLocalization.Away.invSelf (NodeAlgebra.coord a 1))
  have hg0_unit : IsUnit (g0 Polynomial.X) := by
    simp only [g0, Polynomial.aeval_X]
    exact IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (NodeAlgebra.coord a 1))
  let g : Localization.Away (Polynomial.X : Polynomial A) →ₐ[A]
      Localization.Away (NodeAlgebra.coord a 1) :=
    IsLocalization.Away.liftAlgHom Polynomial.X hg0_unit
  have hf_coord0 : f (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)) =
      algebraMap A _ a * algebraMap (Polynomial A) _ Polynomial.X := by
    simp [f, f0]
  have hf_coord1 : f (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1)) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) := by
    simp [f, f0]
  have hf_inv : f (IsLocalization.Away.invSelf (NodeAlgebra.coord a 1)) =
      algebraMap (Polynomial A) _ Polynomial.X := by
    apply (IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial A))).mul_left_cancel
    calc IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) *
          f (IsLocalization.Away.invSelf (NodeAlgebra.coord a 1)) = 1 := by
          rw [← hf_coord1, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      _ = IsLocalization.Away.invSelf (Polynomial.X : Polynomial A) *
          algebraMap (Polynomial A) _ Polynomial.X := by
          rw [mul_comm, IsLocalization.Away.mul_invSelf]
  have hg_X : g (algebraMap (Polynomial A) _ Polynomial.X) =
      IsLocalization.Away.invSelf (NodeAlgebra.coord a 1) := by
    simp [g, g0]
  have hg_inv : g (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) =
      algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1) := by
    apply (IsUnit.of_mul_eq_one_right _
      (IsLocalization.Away.mul_invSelf (NodeAlgebra.coord a 1))).mul_left_cancel
    calc IsLocalization.Away.invSelf (NodeAlgebra.coord a 1) *
          g (IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) = 1 := by
          rw [← hg_X, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      _ = IsLocalization.Away.invSelf (NodeAlgebra.coord a 1) *
          algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1) := by
          rw [mul_comm, IsLocalization.Away.mul_invSelf]
  have hfg : f.comp g = AlgHom.id A (Localization.Away (Polynomial.X : Polynomial A)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show f (g (algebraMap (Polynomial A) _ Polynomial.X)) =
      algebraMap (Polynomial A) _ Polynomial.X
    rw [hg_X, hf_inv]
  have hgf : g.comp f = AlgHom.id A (Localization.Away (NodeAlgebra.coord a 1)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (NodeAlgebra.coord a 1))
    apply NodeAlgebra.hom_ext a
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      show g (f (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0))) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0)
      rw [hf_coord0, map_mul, AlgHom.commutes, hg_X]
      apply (IsLocalization.Away.algebraMap_isUnit (NodeAlgebra.coord a 1)).mul_left_cancel
      calc algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1) *
            (algebraMap A _ a * IsLocalization.Away.invSelf (NodeAlgebra.coord a 1)) =
            algebraMap A _ a := by
            rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
        _ = algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1) *
            algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 0) := by
            rw [← map_mul, mul_comm (NodeAlgebra.coord a 1) (NodeAlgebra.coord a 0),
              NodeAlgebra.coord_zero_mul_coord_one,
              ← IsScalarTower.algebraMap_apply A (NodeAlgebra A a)
                (Localization.Away (NodeAlgebra.coord a 1)) a]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      show g (f (algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1))) =
        algebraMap (NodeAlgebra A a) _ (NodeAlgebra.coord a 1)
      rw [hf_coord1, hg_inv]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf_coord0, hf_coord1⟩

end HodgeAtoms.Stack
