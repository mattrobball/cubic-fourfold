module

public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.algebra

public section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "denominators" =>
  Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

variable (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- On a fixed space any homogeneous denominator killing the negative tail
must contain every pole. The leading coefficient need not be one. -/
theorem hasPoleAlongHomogeneousParameter_dvd_of_recurrence
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (v : LocalizedBorelLoopCohomology F ℂ) (a : ℤ → BorelCohomologyRing F ℂ)
    (hv : BorelLoopExpansionAtInfinity F ℂ v a)
    (s : MvPolynomial Bool ℂ) (hs : s ∈ denominators)
    (hr : ∀ i : ℤ, i < 0 →
      (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s).sum
        (fun j c => c * a (i - (j : ℤ))) = 0)
    (ℓ : MvPolynomial Bool ℂ) (hp : HasPoleAlongHomogeneousParameter F ℓ v) :
    ℓ ∣ s := by
  classical
  let P := algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s
  let u : ℤ → BorelCohomologyRing F ℂ := fun i => P.sum fun j c => c * a (i - (j : ℤ))
  have ha := ((borelLoopExpansionAtInfinity_iff F ℂ v a).mp hv).1
  obtain ⟨N, hN⟩ := borelLoopExpansionAtInfinity_conv_bounded F ℂ P a ha
  let p : BorelLoopCohomologyRing F ℂ :=
    ∑ j ∈ Finset.range (N.toNat + 1), Polynomial.monomial j (u j)
  have hc (i : ℤ) : u i = if 0 ≤ i then p.coeff i.toNat else 0 := by
    split_ifs with hi
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      simp only [p, Int.toNat_natCast, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hn
      · rfl
      · exact hN n (by omega)
    · exact hr i (not_le.mp hi)
  have hne : s ≠ 0 := by
    have hle : denominators ≤ nonZeroDivisors (MvPolynomial Bool ℂ) :=
      Submonoid.closure_le.mpr fun _ h => mem_nonZeroDivisors_of_ne_zero h.1
    exact nonZeroDivisors.ne_zero (hle hs)
  let d : ↥denominators := ⟨s, hs⟩
  have hw : BorelLoopExpansionAtInfinity F ℂ
      (Localization.mk 1 d ⊗ₜ[MvPolynomial Bool ℂ] p) a :=
    (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr
      ⟨ha, d, p, borelLoop_conv_eq_zero_of_trivial F htriv s hne, rfl, hc⟩
  exact ((hasPoleAlongHomogeneousParameter_iff F ℓ v).mp hp).2 d p
    (borelLoopExpansionAtInfinity_eq_of_same F ℂ hv hw)

/-- Restrict an expansion to a fixed space. For either sign, the recurrence
with factors λ ± kz excludes poles outside the indicated contact orders. -/
theorem pole_support_of_fixed_recurrences
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (f : C(F, Y))
    (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    (v : LocalizedBorelLoopCohomology Y ℂ) (a : ℤ → BorelCohomologyRing Y ℂ)
    (hv : BorelLoopExpansionAtInfinity Y ℂ v a)
    (plus : Bool) (K : Finset ℕ) (hK : 0 ∉ K) (e : ℕ) (N : ℕ → ℕ) :
    let L : ℕ → MvPolynomial Bool ℂ := fun k =>
      if plus then MvPolynomial.X true + (k : ℂ) • MvPolynomial.X false
      else MvPolynomial.X true - (k : ℂ) • MvPolynomial.X false
    let s := MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ N j
    (∀ i : ℤ, i < 0 →
      (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s).sum
        (fun j c => c * borelCohomologyRingPullback (R := ℂ) f hf (a (i - (j : ℤ)))) = 0) →
    ∀ k : ℕ, 0 < k → HasPoleAlongHomogeneousParameter F (L k)
      (localizedBorelPullback (R := ℂ) f hf v) → k ∈ K := by
  intro L s hr k hk hp
  have hs : s ∈ denominators := by
    cases plus
    · exact denominator_sub_mem_homogeneousSubmonoid K e N
    · exact denominator_mem_homogeneousSubmonoid K e N
  have hres := borelLoopExpansionAtInfinity_pullback F htriv f hf v a hv
  have hd := hasPoleAlongHomogeneousParameter_dvd_of_recurrence F htriv _ _ hres s hs hr _ hp
  cases plus
  · exact linear_dvd_prod_sub K e N k hK hk hd
  · exact linear_dvd_prod K e N k hK hk hd

end HodgeAtoms
