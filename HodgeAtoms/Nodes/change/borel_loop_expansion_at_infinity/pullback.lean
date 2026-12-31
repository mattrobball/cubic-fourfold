module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- If multiplication by the image of each nonzero element is injective, then so is convolution by
the image of a nonzero polynomial, on sequences vanishing above some exponent. -/
theorem polynomial_conv_eq_zero_of_bounded {A B : Type*} [CommRing A] [Ring B] (f : A →+* B)
    (hf : ∀ a : A, a ≠ 0 → ∀ x : B, f a * x = 0 → x = 0) (P : Polynomial A) (hP : P ≠ 0)
    (b : ℤ → B) (hb : ∃ N : ℤ, ∀ i > N, b i = 0)
    (h : ∀ i : ℤ, (P.map f).sum (fun j c => c * b (i - j)) = 0) (i : ℤ) : b i = 0 := by
  classical
  by_contra hi
  obtain ⟨N, hN⟩ := hb
  obtain ⟨M, hM, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => b z ≠ 0)
    ⟨N, fun z hz => by
      by_contra hlt
      exact hz (hN z (not_le.mp hlt))⟩ ⟨i, hi⟩
  have hs := h (M + P.natDegree)
  rw [Polynomial.sum_over_range' _ (fun n => zero_mul _) (P.natDegree + 1)
    (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.sum_range_succ,
    Finset.sum_eq_zero, zero_add, add_sub_cancel_right, Polynomial.coeff_map] at hs
  · exact hM (hf _ (Polynomial.leadingCoeff_ne_zero.mpr hP) _ hs)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hz : b (M + P.natDegree - j) = 0 := by
      by_contra hne
      have := hmax _ hne
      omega
    rw [hz, mul_zero]

/-- A nonzero polynomial with complex coefficients, read in a polynomial ring over a complex
algebra, is not a zero divisor. -/
theorem polynomial_map_algebraMap_mul_eq_zero {H : Type*} [Ring H] [Algebra ℂ H]
    (a : Polynomial ℂ) (ha : a ≠ 0) (x : Polynomial H)
    (h : a.map (algebraMap ℂ H) * x = 0) : x = 0 := by
  have hm := (Polynomial.monic_mul_leadingCoeff_inv ha).map (algebraMap ℂ H)
  have hc : (a * Polynomial.C (a.leadingCoeff)⁻¹).map (algebraMap ℂ H) * x = 0 := by
    rw [mul_comm a, Polynomial.map_mul, mul_assoc, h, mul_zero]
  exact hm.isRegular.left (by simpa only [mul_zero] using hc)

/-- A polynomial presentation `e` of a complex algebra turns evaluation at `e X` into a map which
is not a zero divisor at nonzero polynomials. -/
theorem aeval_mul_eq_zero_of_polynomial_equiv {H B : Type*} [Ring H] [Algebra ℂ H] [Ring B]
    [Algebra ℂ B] (e : Polynomial H ≃+* B)
    (heC : ∀ c : ℂ, e (Polynomial.C (algebraMap ℂ H c)) = algebraMap ℂ B c)
    (a : Polynomial ℂ) (ha : a ≠ 0) (x : B)
    (h : Polynomial.aeval (e Polynomial.X) a * x = 0) : x = 0 := by
  have hh : (e : Polynomial H →+* B).comp (Polynomial.mapRingHom (algebraMap ℂ H)) =
      ((Polynomial.aeval (e Polynomial.X) : Polynomial ℂ →ₐ[ℂ] B) : Polynomial ℂ →+* B) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe,
        Polynomial.aeval_C, heC]
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, RingHom.coe_coe,
        Polynomial.aeval_X]
  have hE : e (a.map (algebraMap ℂ H)) = Polynomial.aeval (e Polynomial.X) a :=
    congrArg (fun g : Polynomial ℂ →+* B => g a) hh
  have h' := congrArg e.symm h
  rw [← hE, map_mul, RingEquiv.symm_apply_apply, map_zero] at h'
  exact (map_eq_zero_iff e.symm e.symm.injective).mp
    (polynomial_map_algebraMap_mul_eq_zero a ha _ h')

variable (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- For a trivial action, multiplication by a nonzero polynomial in the equivariant parameter is
injective on Borel cohomology. -/
theorem borelLambda_aeval_mul_eq_zero (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : Polynomial ℂ) (ha : a ≠ 0) (x : BorelCohomologyRing F ℂ)
    (h : Polynomial.aeval (borelLambda F ℂ) a * x = 0) : x = 0 := by
  obtain ⟨e, heC, heX⟩ := borelTrivialActionPolynomial F htriv
  rw [← heX] at h
  have hc : ∀ c : ℂ, e (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c)) =
      algebraMap ℂ (BorelCohomologyRing F ℂ) c := fun c =>
    (heC _).trans ((ordinaryToBorelCohomology F htriv).commutes c)
  exact aeval_mul_eq_zero_of_polynomial_equiv (H := OrdinaryCohomologyRing F ℂ)
    (B := BorelCohomologyRing F ℂ) e hc a ha x h

/-- For a trivial action, a nonzero polynomial in the two parameters acts injectively by
convolution on Borel coefficient sequences which vanish above some exponent. -/
theorem borelLoop_conv_eq_zero_of_trivial (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (s : MvPolynomial Bool ℂ) (hs : s ≠ 0) (b : ℤ → BorelCohomologyRing F ℂ)
    (hb : ∃ N : ℤ, ∀ i > N, b i = 0)
    (h : ∀ i : ℤ, ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s).sum
      (fun j c => c * b (i - j)) = 0) (i : ℤ) : b i = 0 := by
  let φ : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun t => if t then Polynomial.C Polynomial.X else Polynomial.X)
  let ψ : Polynomial (Polynomial ℂ) →+* MvPolynomial Bool ℂ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X true))
      (MvPolynomial.X false)
  have hψ : ψ.comp φ = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun t => ?_)
    · simp [φ, ψ]
    · cases t <;> simp [φ, ψ]
  have hφ0 : φ s ≠ 0 := by
    intro h0
    have := congrArg (fun g : MvPolynomial Bool ℂ →+* MvPolynomial Bool ℂ => g s) hψ
    simp only [RingHom.comp_apply, h0, map_zero, RingHom.id_apply] at this
    exact hs this.symm
  let f : Polynomial ℂ →+* BorelCohomologyRing F ℂ :=
    ((Polynomial.aeval (borelLambda F ℂ) : Polynomial ℂ →ₐ[ℂ] BorelCohomologyRing F ℂ) :
      Polynomial ℂ →+* BorelCohomologyRing F ℂ)
  have hmap : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) =
      (Polynomial.mapRingHom f).comp φ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun t => ?_)
    · rw [borelLoopAlgebra_algebraMap_C]
      simp [φ, f]
    · cases t
      · rw [borelLoopAlgebra_algebraMap_X_false]
        simp [φ]
      · refine (borelLoopParamCenterHom_X_true F _).trans ?_
        simp [φ, f]
  refine polynomial_conv_eq_zero_of_bounded f (borelLambda_aeval_mul_eq_zero F htriv) (φ s) hφ0 b hb
    (fun k => ?_) i
  have hk := h k
  rw [hmap] at hk
  exact hk

/-- An expansion at infinity of a localized Borel loop pulls back, along an equivariant map from a
space with trivial action, to an expansion of the pulled-back loop. -/
@[blueprint "borel_loop_expansion_at_infinity_pullback"]
theorem borelLoopExpansionAtInfinity_pullback {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (f : C(F, Y))
    (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    (v : LocalizedBorelLoopCohomology Y ℂ) (a : ℤ → BorelCohomologyRing Y ℂ)
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity F ℂ (localizedBorelPullback (R := ℂ) f hf v)
      (fun i => borelCohomologyRingPullback (R := ℂ) f hf (a i)) := by
  obtain ⟨⟨N, hN⟩, s, p, -, hv, hp⟩ := (borelLoopExpansionAtInfinity_iff Y ℂ v a).mp h
  have hs0 : s.val ≠ 0 := by
    have hle : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} ≤
        nonZeroDivisors (MvPolynomial Bool ℂ) :=
      Submonoid.closure_le.mpr fun s hs => mem_nonZeroDivisors_of_ne_zero hs.1
    exact nonZeroDivisors.ne_zero (hle s.2)
  refine (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr
    ⟨⟨N, fun i hi => by rw [hN i hi, map_zero]⟩, s, borelLoopPullback (R := ℂ) f hf p,
      fun b hb h0 => borelLoop_conv_eq_zero_of_trivial F htriv s.val hs0 b hb h0, ?_, fun i => ?_⟩
  · rw [hv, localizedBorelPullback_eq_lTensor]
    exact LinearMap.lTensor_tmul _ _ _ _
  · have hc : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s.val =
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val).map
          (borelCohomologyRingPullback (R := ℂ) f hf).toRingHom := by
      rw [← borelLoopPullback_apply]
      exact ((borelLoopPullback (R := ℂ) f hf).commutes s.val).symm
    have hi := congrArg (borelCohomologyRingPullback (R := ℂ) f hf) (hp i)
    rw [Polynomial.sum_over_range _ (fun n => zero_mul _), map_sum] at hi
    rw [hc, Polynomial.sum_over_range' _ (fun n => zero_mul _) _
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hi.trans ?_)
    · rw [Polynomial.coeff_map]
      exact (map_mul (borelCohomologyRingPullback (R := ℂ) f hf) _ _).symm
    · rw [borelLoopPullback_apply]
      split_ifs
      · exact (Polynomial.coeff_map _ _).symm
      · exact map_zero _

end HodgeAtoms
