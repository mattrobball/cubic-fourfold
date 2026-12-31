module

public import TauCeti.Algebra.DualNumber.Polynomial
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

public section
open Polynomial AlgebraicGeometry TauCeti
namespace HodgeAtoms

/-- A square-zero thickening of the dual numbers which detects products
of first derivatives, including in characteristic two. -/
theorem bigJFixed_branch_thickening (K : Type) [CommRing K] :
    ∃ (T : Type) (_ : CommRing T) (π : T →+* DualNumber K) (ι : K →+* T),
      (∀ r, π (ι r) = TrivSqZeroExt.inl r) ∧
      TauCeti.AlgebraicGeometry.IsFirstOrderThickening (Spec.map (CommRingCat.ofHom π)) ∧
      ∀ x y, x * y = 0 → (π x).fst = 0 → (π y).fst = 0 → (π x).snd * (π y).snd = 0 := by
  let I : Ideal K[X] := Ideal.span {X ^ 2}
  have h : I * I ≤ I := Ideal.mul_le_right
  let q := Ideal.Quotient.factor h
  let e := dualNumberPolynomialQuotientAlgEquiv K
  let π := e.toAlgHom.toRingHom.comp q
  have hp (f : K[X]) : π (Ideal.Quotient.mk (I * I) f) = aeval (DualNumber.eps : DualNumber K) f :=
    Polynomial.dualNumberPolynomialQuotientAlgEquiv_mk f
  refine ⟨K[X] ⧸ (I * I), inferInstance, π, (Ideal.Quotient.mk _).comp C, ?_, ?_, ?_⟩
  · intro r
    change π (Ideal.Quotient.mk _ (C r)) = _
    rw [hp, aeval_C]
    rfl
  · have hq := (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_quotient_factor_iff h).mpr
      (by rw [pow_two])
    have hs : Function.Surjective π := e.surjective.comp (Ideal.Quotient.factor_surjective h)
    apply (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff _ hs).mpr
    have hk : RingHom.ker π = RingHom.ker q := by
      ext z
      change e (q z) = 0 ↔ q z = 0
      exact map_eq_zero_iff e e.injective
    change RingHom.ker π * RingHom.ker π = ⊥
    rw [hk]
    exact (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff _
      (Ideal.Quotient.factor_surjective h)).mp hq
  · intro x y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hp, hp]
    simp only [DualNumber.fst_aeval_eps, DualNumber.snd_aeval_eps]
    intro hfg hf hg
    change f.coeff 0 = 0 at hf
    change g.coeff 0 = 0 at hg
    change f.coeff 1 * g.coeff 1 = 0
    unfold I at hfg
    rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, Ideal.mem_span_singleton] at hfg
    have hc := X_pow_dvd_iff.mp hfg 2 (by decide)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)] at hc
    simpa [Finset.sum_range_succ, hf, hg] using hc

end HodgeAtoms
