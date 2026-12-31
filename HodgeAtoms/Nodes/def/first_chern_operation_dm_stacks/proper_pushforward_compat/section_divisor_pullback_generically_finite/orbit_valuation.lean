module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots

public section

open Polynomial

namespace HodgeAtoms

/-- An invariant scalar matches the value of a positive power. -/
@[blueprint "orbit_valuation"]
theorem exists_invariant_same_value
    {F K Ω : Type*} [Field F] [Field K] [Field Ω]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (τ : K →+* Ω) {I : Type*} [Finite I] (i0 : I)
    (e : I → (F →+* K)) (he0 : e i0 = algebraMap F K)
    (hexists : ∀ i : I, ∃ σ : K →+* Ω, ∀ a : F, σ (e i0 a) = τ (e i a))
    (hperm : ∀ (i : I) (σ : K →+* Ω), (∀ a : F, σ (e i0 a) = τ (e i a)) →
      ∃ p : Equiv.Perm I, ∀ j a, σ (e j a) = τ (e (p j) a))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (x : F) :
    ∃ (n : ℕ) (y : F), 0 < n ∧ v x ^ n = v y ∧ ∀ i, e i y = e i0 y := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let L : Subfield F :=
    { carrier := {z | ∀ i, e i z = e i0 z}
      zero_mem' := fun i => by simp
      one_mem' := fun i => by simp
      add_mem' := fun ha hb i => by rw [map_add, map_add, ha i, hb i]
      mul_mem' := fun ha hb i => by rw [map_mul, map_mul, ha i, hb i]
      neg_mem' := fun ha i => by rw [map_neg, map_neg, ha i]
      inv_mem' := fun _ ha i => by rw [map_inv₀, map_inv₀, ha i] }
  let P : K[X] := ∏ i, (X - C (e i x))
  have htransfer (i : I) (σ : K →+* Ω) (hσ : ∀ a : F, σ (e i0 a) = τ (e i a)) :
      P.map σ = P.map τ := by
    obtain ⟨p, hp⟩ := hperm i σ hσ
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, hp]
    exact Equiv.prod_comp p (fun j => X - C (τ (e j x)))
  have hcoeff (n : ℕ) : P.coeff n ∈ Set.range ((e i0).comp (algebraMap L F)) := by
    have ht (i : I) (σ : K →+* Ω) (hσ : ∀ a : F, σ (e i0 a) = τ (e i a)) :
        σ (P.coeff n) = τ (P.coeff n) := by
      simpa only [coeff_map] using congrArg (fun Q : Ω[X] => Q.coeff n) (htransfer i σ hσ)
    have hfixed : ∀ g : K ≃ₐ[F] K, g (P.coeff n) = P.coeff n := by
      intro g
      apply RingHom.injective τ
      exact ht i0 (τ.comp g.toRingHom) (fun a => by
        rw [he0, RingHom.comp_apply]
        exact congrArg τ (g.commutes a))
    obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 hfixed
    have hy' : e i0 y = P.coeff n := he0 ▸ hy
    have hyL : y ∈ L := by
      intro i
      obtain ⟨σ, hσ⟩ := hexists i
      apply RingHom.injective τ
      rw [← hσ y, hy']
      exact ht i σ hσ
    exact ⟨⟨y, hyL⟩, hy'⟩
  obtain ⟨Q, hQ⟩ := (mem_lifts P).mp ((lifts_iff_coeff_lifts P).mpr hcoeff)
  have hQ' : (Q.map (algebraMap L F)).map (e i0) = P := by rw [map_map, hQ]
  have hx : IsAlgebraic L x := by
    refine ⟨Q, ?_, ?_⟩
    · intro h
      have hne : P ≠ 0 := (monic_prod_X_sub_C (fun i => e i x) Finset.univ).ne_zero
      exact hne (hQ.symm.trans (by rw [h, Polynomial.map_zero]))
    · rw [aeval_def, ← eval_map]
      apply RingHom.injective (e i0)
      rw [map_zero, ← eval₂_at_apply, ← eval_map, hQ']
      rw [show P = ∏ i, (X - C (e i x)) from rfl, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
  obtain ⟨n, y, hn, -, he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  exact ⟨n, y, hn, he, y.property⟩

end HodgeAtoms
