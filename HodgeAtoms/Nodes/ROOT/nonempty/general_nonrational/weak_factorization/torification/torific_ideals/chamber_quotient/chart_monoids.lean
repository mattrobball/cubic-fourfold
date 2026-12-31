module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.weight_coordinates

/-!
# The monoids of a chart in coordinates adapted to the weight
-/

public section

open TauCeti.Toric

namespace HodgeAtoms

/-- Coordinates in which a weight is `ε` times the first coordinate, for a sign `ε`. -/
theorem exists_signed_weight_coordinates {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) (S : AddSubmonoid (Fin n → ℤ))
    (L : Finset (Fin n → ℤ)) (hL : ∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (r : ℕ) (E : ℤ × ((Fin r → ℤ) →+ ℤ) ≃+ (Fin n → ℤ)) (J : Type) (_ : Finite J) (h : J → ℤ)
      (v : J → (Fin r → ℤ)),
      (∀ p, ∑ k, E p k * w k = ε * p.1) ∧ (∀ j, h j ≠ 0 ∨ v j ≠ 0) ∧
        ∀ p, E p ∈ S ↔ ∀ j, 0 ≤ p.1 * h j + p.2 (v j) := by
  obtain ⟨r, E, J, hJ, h, v, h1, h2, h3⟩ := exists_weight_coordinates w hw S L hL
  rcases hε with rfl | rfl
  · exact ⟨r, E, J, hJ, h, v, fun p => by rw [h1, one_mul], h2, h3⟩
  · refine ⟨r, ((AddEquiv.neg ℤ).prodCongr (AddEquiv.refl _)).trans E, J, hJ, fun j => -h j, v,
      fun p => ?_, fun j => (h2 j).imp_left neg_ne_zero.2, fun p => ?_⟩
    · refine (h1 (-p.1, p.2)).trans ?_
      rw [neg_one_mul]
    · refine (h3 (-p.1, p.2)).trans (forall_congr' fun j => ?_)
      rw [neg_mul, mul_neg]

/-- Let `E` be coordinates in which the weight is `ε` times the first coordinate and the monoid `S`
is cut out by the inequalities `d * h j + m (v j) ≥ 0`. In these coordinates the submonoid `S₀` of
weight zero is the monoid of the characters that are nonnegative on the cone of the `v j`. -/
theorem exists_chart_monoid_equivs {n : ℕ} {w : Fin n → ℤ} {S S₀ : AddSubmonoid (Fin n → ℤ)}
    (h₀ : S₀ ≤ S) (hS₀ : ∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) {ε : ℤ} (hε : ε ≠ 0)
    {N V J : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {l : N →+ V}
    (hl : IsIntegralLattice l) (E : ℤ × (N →+ ℤ) ≃+ (Fin n → ℤ)) (h : J → ℤ) (v : J → N)
    (hE : ∀ p, ∑ k, E p k * w k = ε * p.1)
    (hS : ∀ p, E p ∈ S ↔ ∀ j, 0 ≤ p.1 * h j + p.2 (v j)) :
    ∃ (P : AddSubmonoid (ℤ × (N →+ ℤ)))
      (j₀ : dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) →+ P) (e : P ≃+ S)
      (e₀ : dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) ≃+ S₀),
      (∀ x, x ∈ P ↔ ∀ j, 0 ≤ x.1 * h j + x.2 (v j)) ∧
      (∀ m, (j₀ m : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ))) ∧ (∀ x, (e x : Fin n → ℤ) = E x) ∧
      (AddSubmonoid.inclusion h₀).comp e₀.toAddMonoidHom = e.toAddMonoidHom.comp j₀ := by
  have hP : ∀ x, x ∈ S.comap E.toAddMonoidHom ↔ ∀ j, 0 ≤ x.1 * h j + x.2 (v j) := hS
  have hD : ∀ m, m ∈ dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) ↔
      ((0, m) : ℤ × (N →+ ℤ)) ∈ S.comap E.toAddMonoidHom := fun m => by
    rw [hP, mem_dualSemigroup_hull_image, Set.forall_mem_range]
    refine forall_congr' fun j => ?_
    rw [zero_mul, zero_add]
  have hE₀ : ∀ y ∈ S₀, (E.symm y).1 = 0 := fun y hy => by
    have h1 := hE (E.symm y)
    rw [E.apply_symm_apply, (hS₀ y (h₀ hy)).1 hy] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hε
  have hE₁ : ∀ y ∈ S₀, E (0, (E.symm y).2) = y := fun y hy => by
    rw [← hE₀ y hy, E.apply_symm_apply]
  let j₀ : dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) →+ S.comap E.toAddMonoidHom :=
    { toFun := fun m => ⟨(0, m), (hD m).1 m.2⟩
      map_zero' := rfl
      map_add' := fun a b => Subtype.ext (Prod.ext (add_zero (0 : ℤ)).symm rfl) }
  let e : S.comap E.toAddMonoidHom ≃+ S :=
    { toFun := fun x => ⟨E x, x.2⟩
      invFun := fun y => ⟨E.symm y, by
        change E (E.symm y) ∈ S
        rw [E.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (E.apply_symm_apply y)
      map_add' := fun a b => Subtype.ext (map_add E _ _) }
  let e₀ : dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) ≃+ S₀ :=
    { toFun := fun m => ⟨E (0, m), (hS₀ _ ((hD m).1 m.2)).2 ((hE _).trans (mul_zero ε))⟩
      invFun := fun y => ⟨(E.symm y).2, (hD _).2 (by
        change E (0, (E.symm y).2) ∈ S
        rw [hE₁ y y.2]
        exact h₀ y.2)⟩
      left_inv := fun m => Subtype.ext (congrArg Prod.snd (E.symm_apply_apply (0, (m : N →+ ℤ))))
      right_inv := fun y => Subtype.ext (hE₁ y y.2)
      map_add' := fun a b => Subtype.ext (by
        change E (0, ((a : N →+ ℤ) + b)) = E (0, a) + E (0, b)
        rw [← map_add, Prod.mk_add_mk, add_zero]) }
  exact ⟨S.comap E.toAddMonoidHom, j₀, e, e₀, hP, fun _ => rfl, fun _ => rfl, rfl⟩

end HodgeAtoms
