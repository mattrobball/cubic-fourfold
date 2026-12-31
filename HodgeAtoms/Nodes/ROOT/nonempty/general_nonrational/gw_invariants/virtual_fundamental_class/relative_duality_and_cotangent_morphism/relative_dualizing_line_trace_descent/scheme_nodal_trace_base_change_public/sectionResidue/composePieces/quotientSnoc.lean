module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace HodgeAtoms

universe u

/-- The ideal of the values of the functional of a sequence is the ideal spanned by the sequence. -/
theorem span_range_dotProductEquiv_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) = Ideal.span (Set.range r) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    rw [dotProductEquiv_apply_apply]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨Pi.single i 1, ?_⟩
    rw [dotProductEquiv_apply_apply, dotProduct_single_one]

/-- Dividing `A` by `r_1, …, r_c` and then by the image of `t` is dividing `A` by `r_1, …, r_c, t`. -/
theorem exists_quotientSnocEquiv {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) (t : A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let I₀ := Ideal.span (Set.range (dotProductEquiv (A ⧸ I) (Fin 1) (fun _ => Ideal.Quotient.mk I t)))
    let I' := Ideal.span (Set.range (dotProductEquiv A (Fin (c + 1)) (Fin.snoc r t : Fin (c + 1) → A)))
    ∃ e : ((A ⧸ I) ⧸ I₀) ≃+* (A ⧸ I'), ∀ x : A,
      e (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk I' x := by
  intro I I₀ I'
  have h0 : I₀ = (Ideal.span {t}).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, Set.image_singleton]
    refine (span_range_dotProductEquiv_eq _).trans ?_
    rw [Set.range_const]
  have h1 : I ⊔ Ideal.span {t} = I' := by
    refine Eq.trans ?_ (span_range_dotProductEquiv_eq _).symm
    rw [show I = Ideal.span (Set.range r) from span_range_dotProductEquiv_eq r, Fin.range_snoc,
      ← Ideal.span_union, Set.union_singleton]
  exact ⟨(Ideal.quotEquivOfEq h0).trans ((DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {t})).trans
    (Ideal.quotEquivOfEq h1)), fun x => rfl⟩

end HodgeAtoms
