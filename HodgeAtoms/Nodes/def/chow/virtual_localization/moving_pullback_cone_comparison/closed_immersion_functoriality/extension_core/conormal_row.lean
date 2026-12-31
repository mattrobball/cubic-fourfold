module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section
namespace HodgeAtoms.Stack

/-- Two frames of one module give the same change of coordinates for conormal classes and evaluation on a bundle point. -/
theorem coneSpecialization_conormalRow {S L : Type*} [CommRing S] [CommRing L]
    (K : Ideal S) (y : S →+* L) {D : Type*} [AddCommGroup D] [Module S D]
    (d : D →ₛₗ[Ideal.Quotient.mk K] (S ⧸ K)) (v : D →ₛₗ[y] L)
    {σ : Type*} [Fintype σ] (e : σ → D) (he : Submodule.span S (Set.range e) = ⊤)
    (a : σ → S) (x : σ → L) (ha : ∀ i, d (e i) = Ideal.Quotient.mk K (a i))
    (hx : ∀ i, v (e i) = x i)
    (b : S) (z : L) (u : D) (hb : d u = Ideal.Quotient.mk K b) (hz : v u = z) :
    ∃ h : σ → S, b - ∑ i, h i * a i ∈ K ∧ z = ∑ i, y (h i) * x i := by
  obtain ⟨h, eh⟩ := (Submodule.mem_span_range_iff_exists_fun S (v := e) (x := u)).mp
    (by rw [he]; exact Submodule.mem_top)
  refine ⟨h, Ideal.Quotient.eq_zero_iff_mem.mp ?_, ?_⟩
  · rw [map_sub, ← hb, ← eh, map_sum, map_sum]
    simp only [map_smulₛₗ, ha, smul_eq_mul, map_mul, sub_self]
  · rw [← hz, ← eh, map_sum]
    simp only [map_smulₛₗ, hx, smul_eq_mul]

end HodgeAtoms.Stack
