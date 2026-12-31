module
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public section
open Polynomial PrimeSpectrum
namespace HodgeAtoms.Stack

/-- A closed subset of the complex affine line missing zero misses
some pair of integer points whose sum is one. -/
theorem bigJFixed_integer_avoid (Z : Set (PrimeSpectrum (Polynomial ℂ))) (cl : IsClosed Z)
    (h : PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℂ)) (⊥ : PrimeSpectrum ℂ) ∉ Z) :
    ∃ l : ℤ, ∀ m : ℤ, m = l ∨ m = 1-l →
      PrimeSpectrum.comap (Polynomial.evalRingHom (m : ℂ)) (⊥ : PrimeSpectrum ℂ) ∉ Z := by
  obtain ⟨s,rfl⟩ := (isClosed_iff_zeroLocus Z).mp cl
  rw [mem_zeroLocus] at h
  obtain ⟨p,hp,hne⟩ := Set.not_subset.mp h
  have hn : p ≠ 0 := by
    rintro rfl
    exact hne (Ideal.zero_mem _)
  have hf := (Polynomial.finite_setOfPred_isRoot hn).preimage
    (Int.cast_injective (α := ℂ)).injOn
  have hg := hf.preimage (f := fun x : ℤ => 1-x) (by
    intro a _ b _ hab
    exact sub_right_inj.mp hab)
  obtain ⟨l,hl⟩ := (hf.union hg).exists_notMem
  refine ⟨l,?_⟩
  intro m hm hmem
  have hroot : p.IsRoot (m : ℂ) :=
    (mem_zeroLocus _ _).mp hmem hp
  rcases hm with rfl | rfl
  · exact hl (.inl hroot)
  · exact hl (.inr hroot)
end HodgeAtoms.Stack
