module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The powers of the negative of the total first Chern operator on a homogeneous input. -/
@[blueprint "first_chern_chow_iter_total_neg_pow"]
theorem firstChernChowOperationIter_total_neg_pow
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    let A := fun d => rationalChowGroup Y.X d
    let c : Module.End ℚ (DirectSum ℤ A) :=
      DirectSum.toModule ℚ ℤ _ fun d =>
        (DirectSum.lof ℚ ℤ A (d - 1)).comp (firstChernChowOperation Y hY L d)
    ((-c) ^ j) (DirectSum.lof ℚ ℤ A m γ) =
      DirectSum.lof ℚ ℤ A (m - (j : ℤ))
        (((-1 : ℚ) ^ j) • firstChernChowOperationIter Y hY L j m γ) := by
  intro A c
  have hcast {a b : ℤ} (h : a = b) (x : A a) :
      DirectSum.lof ℚ ℤ A b
        ((h ▸ (LinearMap.id : A a →ₗ[ℚ] A a) : A a →ₗ[ℚ] A b) x) =
      DirectSum.lof ℚ ℤ A a x := by cases h; rfl
  have hc (d : ℤ) (x : A d) :
      c (DirectSum.lof ℚ ℤ A d x) =
        DirectSum.lof ℚ ℤ A (d - 1) (firstChernChowOperation Y hY L d x) := by
    exact DirectSum.toModule_lof ℚ (M := A) (N := DirectSum ℤ A)
      (φ := fun i => (DirectSum.lof ℚ ℤ A (i - 1)).comp
        (firstChernChowOperation Y hY L i)) d x
  induction j with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_smul, firstChernChowOperationIter]
    exact (hcast (by simp : m = m - ((0 : ℕ) : ℤ)) γ).symm
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, hc]
    simp only [pow_succ, mul_neg_one, neg_smul, firstChernChowOperationIter,
      LinearMap.comp_apply, map_neg, map_smul, hcast]

/-- The `0`-fold iterated first Chern operation is the cast along `t = t - 0`. -/
theorem firstChernChowOperationIter_zero {K : Type u} [Field K]
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
    (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : rationalChowGroup Z.X t) :
    firstChernChowOperationIter Z hZ M 0 t x = cast (congrArg (rationalChowGroup Z.X) h) x := by
  have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
      ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
          rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
        cast (congrArg (rationalChowGroup Z.X) hab) y := by
    intro a b hab y; cases hab; rfl
  simp only [firstChernChowOperationIter]
  exact hid h x

/-- The `(e + 1)`-fold iterated first Chern operation is the first Chern operation in degree
`t - e` applied after the `e`-fold one, up to the degree-equality cast. -/
theorem firstChernChowOperationIter_succ {K : Type u} [Field K]
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
    (e : ℕ) (t : ℤ) (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ))
    (x : rationalChowGroup Z.X t) :
    firstChernChowOperationIter Z hZ M (e + 1) t x =
      cast (congrArg (rationalChowGroup Z.X) h)
        (firstChernChowOperation Z hZ M (t - (e : ℤ))
          (firstChernChowOperationIter Z hZ M e t x)) := by
  have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Z.X a),
      ((hab ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a)) :
          rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) y =
        cast (congrArg (rationalChowGroup Z.X) hab) y := by
    intro a b hab y; cases hab; rfl
  simp only [firstChernChowOperationIter, LinearMap.comp_apply]
  exact hid h _

end HodgeAtoms.Stack
