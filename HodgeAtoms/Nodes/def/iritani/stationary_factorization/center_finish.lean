module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.predicate
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_input
import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.divisor_shifted_of_ordinary_laurent
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  {J : Type} [Fintype J] [LinearOrder J]

set_option quotPrecheck false
local notation "Centre[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1
local notation "Primary[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ)
local notation "Regular[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    Polynomial (OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ))

variable (φ : Module.Basis J ℂ
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over)) n))
  (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)
  (j : Fin (r - 1))

/-- The existence part of Proposition `Fourier_bigJtw` at the master-space center follows from
the ordinary Fourier-solution factorization for the Gaussian asymptotic family of the twisted
big J-function (the `bridge` of the route plan): once `t` and `v` satisfy the ordinary value
identity with zero constant term of `t`, the divisor shift, ramified reindexing and all support
and degree conditions of `MasterCenterTwistedStationaryFactorization` follow. -/
theorem masterCenterTwistedStationaryFactors_exists_of_bridge
    (hbridge : let Z := Centre[X,I,r,hr,codimension]
      let D := effectiveNumericalCurveClasses Z.structureMap
      let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
      let B := J ×ₗ (ℕ ×ₗ ℤ)
      let h : H := masterCenterBranchShift X I r hr codimension j
      let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
      let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
      let labelDegree (b : B) : ℤ := degree (ofLex b).1
      let lambdaPower (b : B) : ℤ := (ofLex (ofLex b).2).2
      let weight (b : B) : ℤ := 2 - labelDegree b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
      letI := smoothOfRelativeDimension_dim Z
      let totalWeight (x : D × ℤ) (m : B →₀ ℕ) : ℤ :=
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun b count => (count : ℤ) * weight b)
      let A := LaurentPolynomial H
      ∀ (input : D → (B →₀ ℕ) → LaurentSeries A),
        (∀ d m k p, ((input d m).coeff (-k)).coeff p =
          (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d m (p + 1)).coeff k) →
        ∃ (t : (D × ℤ) → (B →₀ ℕ) → H) (v : (D × ℤ) → (B →₀ ℕ) → Polynomial H),
          t 0 0 = 0 ∧
          v 0 0 = Polynomial.C (scalarJ • (1 : H)) ∧
          (∀ x m, x.2 < 0 ∨ (∃ b, Odd (labelDegree b) ∧ 1 < m b) →
            t x m = 0 ∧ v x m = 0) ∧
          (∀ x m (a : ℕ), (a : ℤ) + totalWeight x m ≠ 2 → (t x m) a = 0) ∧
          (∀ x m (n a : ℕ), (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 →
            ((v x m).coeff n) a = 0) ∧
          OrdinaryFourierSolutionValue Z labelDegree (fun d => (d, 0))
            (fun d => Complex.exp (hScalar r j.val * (ρd d : ℂ))) t v
            (fun x m p =>
              (scalarJ • (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
                (x.2 + (ρd x.1 - m.sum (fun b count => (count : ℤ) * lambdaPower b)))).coeff p))
    : ∃ (τ : Primary[Centre[X,I,r,hr,codimension],J]) (v : Regular[Centre[X,I,r,hr,codimension],J]),
        MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j τ v := by
  classical
  let Z := Centre[X,I,r,hr,codimension]
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let B := J ×ₗ (ℕ ×ₗ ℤ)
  let h : H := masterCenterBranchShift X I r hr codimension j
  let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
  let monomialShift : ℤ := centerAmplitudePower r hr
  let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
  let labelDegree (b : B) : ℤ := degree (ofLex b).1
  let lambdaPower (b : B) : ℤ := (ofLex (ofLex b).2).2
  let weight (b : B) : ℤ := 2 - labelDegree b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
  letI := smoothOfRelativeDimension_dim Z
  let totalWeight (x : D × ℤ) (m : B →₀ ℕ) : ℤ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
      Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
      m.sum (fun b count => (count : ℤ) * weight b)
  let A := LaurentPolynomial H
  letI : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
  obtain ⟨input, hinput⟩ := masterCenterTwistedInput_exists X I r hr codimension g φ degree hφ
  obtain ⟨t, v, ht0, hv0, hsupp, hdegT, hdegV, hord⟩ := hbridge input hinput
  let τ : (D × ℤ) → (B →₀ ℕ) → H := Function.update t 0 (Function.update (t 0) 0 h)
  have hτ_zero : τ (0, 0) 0 = h := by
    dsimp only [τ]
    rw [show ((0 : D), (0 : ℤ)) = (0 : D × ℤ) from rfl]
    rw [Function.update_self, Function.update_self]
  have hτ_apply : ∀ x m, τ x m = if x = 0 ∧ m = 0 then h else t x m := by
    intro x m
    by_cases hx : x = 0
    · subst hx
      by_cases hm : m = 0
      · subst hm
        simp [τ, ht0]
      · simp [τ, Function.update, hm]
    · simp [τ, Function.update, hx]
  have hNil : IsNilpotent h := by
    have hh_mem : h ∈ DirectSum.summand ℂ (QRR.cohomologyPart Z) 2 := by
      rw [DirectSum.summand_def]
      dsimp only [h]
      rw [masterCenterBranchShift_def X I r hr codimension j]
      exact ⟨_, rfl⟩
    have hpow_mem : ∀ k : ℕ, h ^ k ∈ DirectSum.summand ℂ (QRR.cohomologyPart Z) (2 * k) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, mul_zero]
        exact SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (QRR.cohomologyPart Z))
      | succ k ih =>
        rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
        exact SetLike.mul_mem_graded (A := DirectSum.summand ℂ (QRR.cohomologyPart Z)) ih hh_mem
    refine ⟨TopologicalSpace.dim Z.over.left + 1, ?_⟩
    exact QRR.cohomology_eq_zero Z (2 * (TopologicalSpace.dim Z.over.left + 1)) (by omega)
      (h ^ (TopologicalSpace.dim Z.over.left + 1)) (hpow_mem _)
  let Aout (x : D × ℤ) (m : B →₀ ℕ) : LaurentPolynomial H :=
    (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
      (x.2 + (ρd x.1 - m.sum (fun b count => (count : ℤ) * lambdaPower b)))
  have hsol : DivisorShiftedFourierSolutionValue Z labelDegree (fun d => (d, 0)) h
      (fun d => hScalar r j.val * (ρd d : ℂ)) τ v
      (fun x m p =>
        (scalarJ • ((IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) * Aout x m)).coeff p) := by
    refine divisorShiftedFourierSolutionValue_of_ordinary_laurent Z labelDegree h hNil
      (fun d => hScalar r j.val * (ρd d : ℂ)) scalarJ t v Aout ht0 ?_
    simpa only [Aout] using hord
  have hsupp_tau : ∀ x m, x.2 < 0 ∨ (∃ b, Odd (labelDegree b) ∧ 1 < m b) →
      τ x m = 0 ∧ v x m = 0 := by
    intro x m hx
    have hnot : ¬ (x = 0 ∧ m = 0) := by
      rintro ⟨hx0, hm0⟩
      have hx2 : x.2 = 0 := by rw [hx0]; rfl
      rcases hx with h1 | ⟨b, -, hgt⟩
      · omega
      · rw [hm0] at hgt
        simp at hgt
    rw [hτ_apply x m, if_neg hnot]
    exact hsupp x m hx
  have hdeg_tau : ∀ x m (a : ℕ), (a : ℤ) + totalWeight x m ≠ 2 → (τ x m) a = 0 := by
    intro x m a ha
    rw [hτ_apply x m]
    by_cases hxm : x = 0 ∧ m = 0
    · obtain ⟨hx0, hm0⟩ := hxm
      rw [if_pos ⟨hx0, hm0⟩]
      have htw : totalWeight x m = 0 := by
        rw [hx0, hm0]
        simp [totalWeight]
      have ha2 : a ≠ 2 := by
        intro h
        apply ha
        rw [h, htw]
        norm_num
      dsimp only [h]
      rw [masterCenterBranchShift_def X I r hr codimension j]
      exact DirectSum.of_eq_of_ne 2 a _ ha2
    · rw [if_neg hxm]
      exact hdegT x m a ha
  have hdeg_v : ∀ x m (n a : ℕ),
      (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 → ((v x m).coeff n) a = 0 :=
    hdegV
  have hslope : (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) = 1 ∨
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) = 2 := by
    have hr1 : (0 : ℤ) < (r : ℤ) - 1 := by omega
    rw [ramificationIndex_natCast]
    by_cases he : Even (r : ℤ)
    · rw [if_pos he]
      left
      exact Int.ediv_self (ne_of_gt hr1)
    · rw [if_neg he]
      right
      exact Int.mul_ediv_cancel 2 (ne_of_gt hr1)
  have hrate_pos : 0 < (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) := by
    rcases hslope with hs | hs <;> omega
  have hφ'inj : Function.Injective (fun y : D × ℤ =>
      (y.1, monomialShift +
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * y.2)) := by
    intro y y' hy
    simp only [Prod.mk.injEq] at hy
    have h2 : (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * y.2 =
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * y'.2 := by
      omega
    have hy2 : y.2 = y'.2 := by
      rcases hslope with hs | hs
      · rw [hs] at h2
        simpa using h2
      · rw [hs] at h2
        omega
    exact Prod.ext hy.1 hy2
  have hvfull_orig : centerRamifiedReindex r hr monomialShift (fun x m => v x m)
      (0, monomialShift) 0 = Polynomial.C (scalarJ • (1 : H)) := by
    rw [centerRamifiedReindex_def]
    have harg : ((0 : D), monomialShift) =
        (fun y : D × ℤ => (y.1, monomialShift +
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * y.2))
          ((0 : D), (0 : ℤ)) := by
      simp
    rw [harg, hφ'inj.extend_apply]
    exact hv0
  have hvfull_zero : ∀ x m, x.2 < monomialShift →
      centerRamifiedReindex r hr monomialShift (fun x m => v x m) x m = 0 := by
    intro x m hx
    rw [centerRamifiedReindex_def]
    rw [Function.extend_def]
    split_ifs with hmem
    · have hz := Classical.choose_spec hmem
      have hz2 : (Classical.choose hmem).2 < 0 := by
        have h1 : monomialShift +
            (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) *
              (Classical.choose hmem).2 = x.2 :=
          congrArg Prod.snd hz
        have hmul : (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) *
              (Classical.choose hmem).2 < 0 := by omega
        by_contra hge
        push_neg at hge
        have hnonneg : 0 ≤ (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) *
              (Classical.choose hmem).2 :=
          mul_nonneg (le_of_lt hrate_pos) hge
        omega
      exact (hsupp (Classical.choose hmem) m (Or.inl hz2)).2
    · rfl
  refine ⟨τ, v, ?_⟩
  rw [MasterCenterTwistedStationaryFactorization_eq]
  dsimp only
  exact ⟨hτ_zero, hv0, hsupp_tau, hdeg_tau, hdeg_v, hvfull_orig, hvfull_zero, input, hinput, hsol⟩

end

end HodgeAtoms
