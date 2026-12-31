module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.comparison
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import Mathlib.Tactic

import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_scale
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.dual
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.euler.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)

/-- Coordinate comparison on a single weight, on a finite universal alphabet. -/
theorem lineTwistedBigJ_qrr
    (a : ℤ) (ha : a = -1 ∨ a = 1) (ha0 : 0 ∉ ({a} : Finset ℤ))
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    {J : Type} [Fintype J] [LinearOrder J]
    (ψ : Module.Basis J ℂ (CohomologyRing Y))
    (deg : J → ℕ) (hψ : ∀ i, ψ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (deg i))
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) :
    let D := effectiveNumericalCurveClasses Y.over.hom
    let ρ := bundleFirstChernDegree Y (V ⟨a, Finset.mem_singleton_self a⟩)
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let wt := bulkWeightOfFinset deg U
    let pos := bulkPos (U := U)
    let big := twistedBigJCoefficient ψ deg (dualVectors Y ψ)
      (gradedBundleEquivariantEulerClass Y {a} V)
      (fun r β x p => (inverseEulerTwistedCorrelator Y {a} ha0 V r p).2 β x)
    ∃ t : (qrrAdmissibleCompletion Y 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs,
      (∀ n, t.1.1 n = centerQrrFinsetInputStage ω (V := cohomologyPart Y) ψ deg U n) ∧
      ∀ (d : D) (L : ℕ) (k : ℤ) (b : J)
        (m : ↥U →₀ ℕ) (even : {u // Even (wt u)} →₀ ℕ) (odd : Finset {u // Odd (wt u)}),
        (∀ u h, even ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ odd then 1 else 0) →
        ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D wt,
          Ideal.Quotient.mk (filtration ω wt pos n) f =
            loopCoord ω wt pos ψ n k b
              (((qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono wt {a} ha0 V).jFunction
                ψ deg hψ t).1 n) →
          (polyBasis D wt).repr f ((L,d),(even,odd)) =
            (a : ℂ) ^ ρ d * ψ.repr ((big d
              (m.embDomain (Function.Embedding.subtype _)) k).coeff
                (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) b := by
  rcases ha with rfl | rfl
  · intro D ρ ω wt pos big
    obtain ⟨t,ht⟩ := exists_centerQrrFinsetInput Y 𝒜 h𝒜 ψ deg hψ U
    refine ⟨t,ht,?_⟩
    intro d L k b m ev od hev hod
    rw [Int.cast_neg, Int.cast_one]
    exact centerQrrJFunction_euler_coordinate Y 𝒜 h𝒜 ha0 V ψ deg hψ U t ht
      ⟨-1, Finset.mem_singleton_self _⟩ rfl d L k b
      (fun v hv => (hv (Subtype.ext (Finset.mem_singleton.mp v.2))).elim) m ev od hev hod
  intro D ρ ω wt pos big
  obtain ⟨t,ht⟩ := exists_centerQrrFinsetInput Y 𝒜 h𝒜 ψ deg hψ U
  refine ⟨t,ht,?_⟩
  intro d L k b m ev od hev hod
  let _ : Module ℚ (CohomologyRing Y) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨hω0,hfinite⟩ := ampleEnergy_nonneg_and_finite Y.over.hom 𝒜 h𝒜
  obtain ⟨hbound,hcp,hc2⟩ := twistedCorrelators_facts Y ha0 V ψ deg hψ
  have hp (j : ↥U) : ((deg (bulkCls j.1) : ℤ) : ZMod 2) = (wt j : ℤ) := by
    unfold wt
    rw [bulkWeightOfFinset_apply]
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    change _ % 2 = _ % 2
    omega
  have hP (n : ℕ) : IsSuperParity (stageParity (novikovDegree Y) ω wt pos n) :=
    stageParity_isSuperParity _ _ _ _ n (qrrStage_supercomm Y 𝒜 pos wt n)
  let rk := (∏ i : ({1} : Finset ℤ), equivariantEulerFactor i (-(bundleRank Y (V i) : ℤ)))
  let tc := twistCohomologyClass Y ha0 V (-1)
  let c := (-1 : ℂ) ^ (-(ρ d))
  have hc : c = 1 ∨ c = -1 := by
    rcases Int.even_or_odd (-(ρ d)) with h|h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  have h0 : d = 0 → c = 1 := by
    intro hd
    simp [c,hd]
  have hw : eulerNormalizationWeight Y ha0 V (Multiplicative.ofAdd d) =
      LaurentPolynomial.C 1 * LaurentPolynomial.T (-(ρ d)) := by
    rw [eulerNormalizationWeight_apply, Finset.prod_eq_single_of_mem
      (⟨1, Finset.mem_singleton_self 1⟩ : ({1} : Finset ℤ)) (Finset.mem_univ _)]
    · rw [equivariantEulerFactor_def]
      simp [ρ]
    · intro i _ h
      exact (h (Subtype.ext (Finset.mem_singleton.mp i.2))).elim
  let cor := fun (n : ℕ) (β : ↥D) (x : Fin n → CohomologyRing Y) (p : Fin n → ℕ) =>
    (inverseEulerTwistedCorrelator Y {1} ha0 V n p).2 β x
  have hscale (n : ℕ) (x : Fin n → CohomologyRing Y) (p : Fin n → ℕ) :
      c • cor n d x p =
        rk * (LaurentPolynomial.C c * LaurentPolynomial.T (-(ρ d))) *
          polyInvLambdaToLaurent (twistedCorrelators Y ha0 V n d x p) := by
    unfold cor
    rw [inverseEulerTwistedCorrelator_eq_qrr, eulerNormalizationTwistedCorrelator_scaling, hw]
    rcases hc with h|h <;> simp only [h, one_smul, neg_smul, map_neg, neg_mul, mul_neg] <;> rfl
  obtain ⟨N,hN⟩ := centerQrrBigJ_coordinate (novikovDegree Y) ω (even_novikovDegree Y)
    (map_add ω) hω0 (fun n => hfinite _) ψ deg (dualVectors Y ψ)
    (gradedBundleEquivariantEulerClass Y {1} V)
    (fun n β x p => c • cor n β x p)
    (twistedCorrelators Y ha0 V) hcp hc2 hbound (twistedCorrelators_perm Y ha0 V ψ deg hψ)
    (dualVectors Y ψ) tc.natDegree (fun j => tc.coeff j) rk ρ (map_zero ρ) d L k b hscale
    (fun i => normalized_euler_dual_coord Y ha0 V _ _ (dualVectors Y ψ i) (ψ.coord b)
      (normalized_graded_euler Y ha0 V)) U m wt pos hp
    (polyVar_mem_filtration_zero ω deg U) hP ev od hev hod
  refine ⟨N, fun n hn f hf => ?_⟩
  rw [qrrNormalizedTwist_jFunction_val, jFamily_def, ht, centerQrrFinsetInputStage_def] at hf
  refine (hN n hn f hf).trans ?_
  rw [twistedBigJCoefficient_smul _ _ _ _ cor _ _ _ c hc h0, AddMonoidAlgebra.coeff_smul_apply,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, Int.cast_one, one_zpow]
  have he : (-1 : ℂ) ^ ρ d * c = 1 := by
    unfold c
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [he]
  rfl

end HodgeAtoms
