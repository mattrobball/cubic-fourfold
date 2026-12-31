module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.predicate
import HodgeAtoms.Nodes.«def».iritani.master_center_twisted_stationary_factors.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_finish
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ordinaryFourierSolutionValue_glue_finite
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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

/-- Proposition `Fourier_bigJtw` at the master-space center, before substituting
the restricted master J-function for the formal descendant variables. -/
@[blueprint "master_center_twisted_stationary_factors_exist"]
theorem masterCenterTwistedStationaryFactors_exists :
    ∃ (τ : Primary[Centre[X,I,r,hr,codimension],J]) (v : Regular[Centre[X,I,r,hr,codimension],J]),
      MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j τ v := by
  classical
  apply masterCenterTwistedStationaryFactors_exists_of_bridge X I r hr codimension g φ degree hφ j
  intro Z D H B h scalarJ ρd labelDegree lambdaPower weight totalWeight A input hi
  have hpair0 : hScalar r j.val * (ρd 0 : ℂ) = 0 := by
    have hρ0 : ρd 0 = 0 := by
      dsimp only [ρd]
      rw [masterFourierNovikovExponents_center_snd]
      change degreeOnNumericalQuotient _ _ 0 = 0
      exact map_zero _
    simp [hρ0]
  have hc : scalarJ ≠ 0 := by
    dsimp only [scalarJ]
    rw [qAmplitude_def, qPhase_def]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hr1)))
  have hχ : Complex.exp (hScalar r j.val * (ρd 0 : ℂ)) = 1 := by rw [hpair0, Complex.exp_zero]
  obtain ⟨t, v, ht, hv, hs, hd, ho⟩ :=
    ordinaryFourierSolutionValue_glue_finite Z labelDegree (fun d => Complex.exp (hScalar r j.val * (ρd d : ℂ))) hχ scalarJ hc
      (fun x m p =>
              (scalarJ • (masterCenterChernGaussian X I r hr codimension j (input x.1 m)).coeff
                (x.2 + (ρd x.1 - m.sum (fun b count => (count : ℤ) * lambdaPower b)))).coeff p)
      (fun x m (y : H) (w : Polynomial H) =>
          (∀ a : ℕ, (a : ℤ) + totalWeight x m ≠ 2 → y a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 → (w.coeff n) a = 0))
      (masterCenterGaussian_finite X I r hr codimension g φ degree hφ j input hi)
  exact ⟨t, v, ht, hv, hs, fun x m => (hd x m).1, fun x m => (hd x m).2, ho⟩

/-- Uniqueness of the pair `(τ, v)` satisfying `MasterCenterTwistedStationaryFactorization`. -/
theorem masterCenterTwistedStationaryFactors_unique
    {τ₁ τ₂ : Primary[Centre[X,I,r,hr,codimension],J]}
    {v₁ v₂ : Regular[Centre[X,I,r,hr,codimension],J]}
    (h₁ : MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j τ₁ v₁)
    (h₂ : MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j τ₂ v₂) :
    τ₁ = τ₂ ∧ v₁ = v₂ := by
  classical
  let Z := Centre[X,I,r,hr,codimension]
  let T : TopCat.{0} := TopCat.of (ComplexPoint Z.over)
  let h : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ :=
    masterCenterBranchShift X I r hr codimension j
  let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
  let ρd (d : effectiveNumericalCurveClasses Z.structureMap) :=
    ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
  let labelDegree (b : J ×ₗ (ℕ ×ₗ ℤ)) : ℤ := degree (ofLex b).1
  rw [MasterCenterTwistedStationaryFactorization_eq] at h₁ h₂
  dsimp only at h₁ h₂
  obtain ⟨_, hv₁0, hsupp₁, _, _, _, _, input₁, hinput₁, hsol₁⟩ := h₁
  obtain ⟨_, hv₂0, hsupp₂, _, _, _, _, input₂, hinput₂, hsol₂⟩ := h₂
  have hinput_eq : input₁ = input₂ := by
    funext d m
    apply HahnSeries.ext
    funext n
    apply LaurentPolynomial.ext
    intro p
    have h1 := hinput₁ d m (-n) p
    have h2 := hinput₂ d m (-n) p
    rw [neg_neg] at h1 h2
    exact h1.trans h2.symm
  subst hinput_eq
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
  have hpair0 : hScalar r j.val * (ρd 0 : ℂ) = 0 := by
    have hρ0 : ρd 0 = 0 := by
      dsimp only [ρd]
      rw [masterFourierNovikovExponents_center_snd]
      change degreeOnNumericalQuotient _ _ 0 = 0
      exact map_zero _
    simp [hρ0]
  have hc : scalarJ ≠ 0 := by
    dsimp only [scalarJ]
    rw [qAmplitude_def, qPhase_def]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hr1)))
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let b : Module.Basis (Fin (Fintype.card J)) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) :=
    (φ.map (complexBettiToTauCeti T)).reindex eJ
  let deg : Fin (Fintype.card J) → ℕ := fun a => degree (eJ.symm a)
  have hdeg : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x := by
    intro a
    obtain ⟨x, hx⟩ := hφ (eJ.symm a)
    refine ⟨(complexBettiCompare T (deg a)).symm x, ?_⟩
    dsimp only [b]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, hx]
    change DirectSum.congrLinearEquiv (fun n => (complexBettiCompare T n).symm)
      (DirectSum.of _ (deg a) x) = _
    rw [← LinearEquiv.coe_toLinearMap, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_of]
    rfl
  exact divisorShiftedFourierSolutionValue_unique Z labelDegree h hNil
    (fun d => hScalar r j.val * (ρd d : ℂ)) hpair0 scalarJ hc
    (Fintype.card J) b deg hdeg _ hv₁0 hv₂0 hsupp₁ hsupp₂ hsol₁ hsol₂

/-- Proposition `Fourier_bigJtw` at the master-space center determines a unique pair `(τ, v)`
satisfying `MasterCenterTwistedStationaryFactorization`. -/
theorem masterCenterTwistedStationaryFactors_existsUnique :
    ∃! p : Primary[Centre[X,I,r,hr,codimension],J] × Regular[Centre[X,I,r,hr,codimension],J],
      MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j p.1 p.2 := by
  obtain ⟨τ, v, h⟩ :=
    masterCenterTwistedStationaryFactors_exists X I r hr codimension g φ degree hφ j
  refine ⟨(τ, v), h, ?_⟩
  intro p hp
  have hpair := masterCenterTwistedStationaryFactors_unique X I r hr codimension g φ degree hφ j
    (τ₁ := p.1) (τ₂ := τ) (v₁ := p.2) (v₂ := v) hp h
  exact Prod.ext hpair.1 hpair.2

/-- The stationary primary series in the independent scaled descendant variables. -/
def masterCenterTwistedStationaryTau : Primary[Centre[X,I,r,hr,codimension],J] :=
  (masterCenterTwistedStationaryFactors_existsUnique X I r hr codimension g φ degree hφ j).choose.1

/-- The normalized stationary regular series `v^(norm)`: the common monomial
`t_Z^(r/2)` of the complete branch constant is removed by the reindexing in
`MasterCenterTwistedStationaryFactorization`, while its scalar part is retained. -/
def masterCenterTwistedStationaryV : Regular[Centre[X,I,r,hr,codimension],J] :=
  (masterCenterTwistedStationaryFactors_existsUnique X I r hr codimension g φ degree hφ j).choose.2

/-- The two chosen series satisfy the same normalization and factorization together. -/
theorem masterCenterTwistedStationaryFactors_spec :
    MasterCenterTwistedStationaryFactorization X I r hr codimension g φ degree hφ j
      (masterCenterTwistedStationaryTau X I r hr codimension g φ degree hφ j)
      (masterCenterTwistedStationaryV X I r hr codimension g φ degree hφ j) :=
  (masterCenterTwistedStationaryFactors_existsUnique X I r hr codimension g φ degree hφ j).choose_spec.1

end

end HodgeAtoms
