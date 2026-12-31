module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

public section
namespace HodgeAtoms
open IsLocalRing
open TauCeti.IsRegularLocalRing

/-- If an ideal in a regular local ring contains the square of the maximal ideal, the product
of two elements outside the ideal cannot belong to its square. -/
theorem crossPole_product_notMem {R : Type} [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R) (hi : maximalIdeal R ^ 2 ≤ I) {x y : R} (hx : x ∉ I) (hy : y ∉ I) :
    x * y ∉ I ^ 2 := by
  suffices ∀ n : ℕ, ∀ {S : Type} [CommRing S] [IsRegularLocalRing S],
      (maximalIdeal S).spanFinrank = n → ∀ J : Ideal S, maximalIdeal S ^ 2 ≤ J →
      ∀ a b : S, a ∉ J → b ∉ J → a * b ∉ J ^ 2 from this _ rfl I hi x y hx hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S _ _ hn J hJ a b ha hb hab
    have proper : J ≠ ⊤ := fun hj => ha (hj.symm ▸ (show a ∈ (⊤ : Ideal S) from trivial))
    by_cases h : J ≤ maximalIdeal S ^ 2
    · have eq := le_antisymm h hJ
      subst J
      have order (a : S) (ha : a ∉ maximalIdeal S ^ 2) :
          ∃ d : ℕ, d ≤ 1 ∧ a ∈ maximalIdeal S ^ d ∧ a ∉ maximalIdeal S ^ (d+1) := by
        by_cases h : a ∈ maximalIdeal S
        · exact ⟨1, le_rfl, by simpa, ha⟩
        · exact ⟨0, by decide, by simp, by simpa only [zero_add, pow_one] using h⟩
      obtain ⟨i,hi,ai,ai'⟩ := order a ha
      obtain ⟨j,hj,bj,bj'⟩ := order b hb
      rw [← pow_mul] at hab
      exact mul_notMem_maximalIdeal_pow_succ ai ai' bj bj' (Ideal.pow_le_pow_right (by omega) hab)
    obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp h
    have hm : t ∈ maximalIdeal S := le_maximalIdeal proper ht
    let L := Ideal.span {t}
    let f := Ideal.Quotient.mk L
    have : IsRegularLocalRing (S ⧸ L) := quotient_span_singleton hm ht'
    have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
    have dim := spanFinrank_maximalIdeal_quotient_span_singleton_add_one
      (show t ≠ 0 from fun e => ht' (e.symm ▸ Ideal.zero_mem _))
    have lower : (maximalIdeal (S ⧸ L)).spanFinrank < n := by
      rw [← hn]
      exact Nat.lt_of_succ_le dim.le
    have pre : Ideal.comap f (J.map f) = J := by
      rw [Ideal.comap_map_of_surjective f sur]
      exact sup_eq_left.mpr (by
        change RingHom.ker (Ideal.Quotient.mk L) ≤ J
        rw [Ideal.mk_ker]
        exact (Ideal.span_singleton_le_iff_mem _).mpr ht)
    have hi : maximalIdeal (S ⧸ L) ^ 2 ≤ J.map f := by
      rw [← map_maximalIdeal_of_surjective f sur, ← Ideal.map_pow]
      exact Ideal.map_mono hJ
    apply ih _ lower rfl _ hi (f a) (f b)
      (fun h => ha (show a ∈ J from pre ▸ (show a ∈ Ideal.comap f (J.map f) from h)))
      (fun h => hb (show b ∈ J from pre ▸ (show b ∈ Ideal.comap f (J.map f) from h)))
    rw [← map_mul, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hab

end HodgeAtoms
