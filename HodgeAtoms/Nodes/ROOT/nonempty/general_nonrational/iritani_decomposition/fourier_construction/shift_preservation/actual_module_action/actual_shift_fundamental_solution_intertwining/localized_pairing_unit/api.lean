module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin_lambda
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.pure_degree_expansion
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.infinity_component
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.cap_general
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.centerFactor
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.normalFactorValues
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complex_classes
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct BigOperators
open AlgebraicTopology.Singular

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over

/-- Evaluation of `masterComponentIntegralX` on a pure tensor in the trivial-action
Künneth presentation. -/
theorem masterComponentIntegralX_trivialAction
    (X : SmoothProjectiveComplexVariety) (a : A)
    (x : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : ChartedSpace (Fin (2 * TopologicalSpace.dim X.scheme) → ℝ) (ComplexPoint X.over) :=
      complexChartRealCharts (TopologicalSpace.dim X.scheme) (ComplexPoint X.over)
    masterComponentIntegralX X
        (trivialActionLocalizedHom (ComplexPoint X.over) (fun _ _ => rfl) (a ⊗ₜ[ℂ] x)) =
      a * algebraMap ℂ A
        (ordinaryComplexIntegral (ComplexPoint X.over) (2 * TopologicalSpace.dim X.scheme)
          (complexChartTauOrientationData (TopologicalSpace.dim X.scheme)
            (ComplexPoint X.over)) x) := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let nX := TopologicalSpace.dim X.scheme
  let : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) :=
    complexChartRealCharts nX (ComplexPoint X.over)
  change localizedComplexBorelIntegral (ComplexPoint X.over) (2 * nX)
      (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl)
      (trivialActionLocalizedHom (ComplexPoint X.over) (fun _ _ => rfl) (a ⊗ₜ[ℂ] x)) = _
  exact localizedComplexBorelIntegral_trivialAction (ComplexPoint X.over) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl) a x

/-- Evaluation of `masterComponentIntegralZ` on a pure tensor in the trivial-action
Künneth presentation. -/
theorem masterComponentIntegralZ_trivialAction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (a : A)
    (x : OrdinaryCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (Zc[X.over, I]).hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    letI : IsProjective (Zc[X.over, I]).hom := by
      obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
      have := P.isClosedImmersion
      exact ⟨⟨{ ambientDimension := P.ambientDimension
                immersion := I.subschemeι ≫ P.immersion
                immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
    letI : ChartedSpace (Fin (2 * TopologicalSpace.dim I.subscheme) → ℝ)
        (ComplexPoint Zc[X.over, I]) :=
      complexChartRealCharts (TopologicalSpace.dim I.subscheme) (ComplexPoint Zc[X.over, I])
    masterComponentIntegralZ X I
        (trivialActionLocalizedHom (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
          (a ⊗ₜ[ℂ] x)) =
      a * algebraMap ℂ A
        (ordinaryComplexIntegral (ComplexPoint Zc[X.over, I])
          (2 * TopologicalSpace.dim I.subscheme)
          (complexChartTauOrientationData (TopologicalSpace.dim I.subscheme)
            (ComplexPoint Zc[X.over, I])) x) := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let nZ := TopologicalSpace.dim I.subscheme
  let : SmoothOfRelativeDimension nZ (Zc[X.over, I]).hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective (Zc[X.over, I]).hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Zc[X.over, I]) :=
    complexChartRealCharts nZ (ComplexPoint Zc[X.over, I])
  change localizedComplexBorelIntegral (ComplexPoint Zc[X.over, I]) (2 * nZ)
      (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl)
      (trivialActionLocalizedHom (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
        (a ⊗ₜ[ℂ] x)) = _
  exact localizedComplexBorelIntegral_trivialAction (ComplexPoint Zc[X.over, I]) (2 * nZ)
    (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl) a x

/-- The localized image of a constant pure Borel class on a trivial-action space expands in the
equivariant parameter with ordinary classes. -/
theorem borelLoopToRational_C_pure_expansion
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (t : ℕ)
    (V : BorelCohomologyRing F ℂ)
    (hV : V = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * t) (V (2 * t))) :
    ∃ u : Fin (t + 1) → OrdinaryCohomologyRing F ℂ,
      (∀ i : Fin (t + 1), ∃ α : (TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        u i = DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α) ∧
      V = ∑ i : Fin (t + 1),
        ordinaryToBorelCohomology F htriv (u i) *
          (-borelLambda F ℂ) ^ (t - i.val) ∧
      borelLoopToRational F (Polynomial.C V) =
        ∑ i : Fin (t + 1),
          trivialActionLocalizedHom F htriv
            (((-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) ^ (t - i.val)) ⊗ₜ[ℂ]
              u i) := by
  obtain ⟨u, hu, hVraw⟩ := trivialAction_borel_pure_degree_expansion F htriv t V hV
  refine ⟨u, hu, hVraw, ?_⟩
  have hlam : localizedLambda F = algebraMap A (LocalizedBorelLoopCohomology F ℂ)
      (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) := by
    rw [localizedLambda_def]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) A
      (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.X true)).symm
  have hAlg : ∀ s : A, algebraMap A (LocalizedBorelLoopCohomology F ℂ) s =
      trivialActionLocalizedHom F htriv (s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
    intro s
    rw [(trivialActionLocalizedHom_spec F htriv).1 s 1, map_one, map_one]
    rfl
  have hscalar : ∀ (s : A) (x : OrdinaryCohomologyRing F ℂ),
      trivialActionLocalizedHom F htriv (s ⊗ₜ[ℂ] x) =
        algebraMap A (LocalizedBorelLoopCohomology F ℂ) s *
          trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] x) := by
    intro s x
    rw [hAlg s, ← map_mul (trivialActionLocalizedHom F htriv)]
    congr 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hterm : ∀ i : Fin (t + 1),
      borelLoopToRational F (Polynomial.C (ordinaryToBorelCohomology F htriv (u i) *
          (-borelLambda F ℂ) ^ (t - i.val))) =
        trivialActionLocalizedHom F htriv
          (((-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) ^ (t - i.val)) ⊗ₜ[ℂ]
            u i) := by
    intro i
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, borelLoopToRational_mul,
      borelLoopToRational_pow, map_neg, borelLoopToRational_C_ordinary,
      borelLoopToRational_C_lambda, hlam]
    rw [show -(algebraMap A (LocalizedBorelLoopCohomology F ℂ)
          (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true))) =
        algebraMap A (LocalizedBorelLoopCohomology F ℂ)
          (-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) by rw [map_neg]]
    rw [← map_pow]
    have hcomm : ∀ (s : A) (v : LocalizedBorelLoopCohomology F ℂ),
        v * algebraMap A (LocalizedBorelLoopCohomology F ℂ) s =
          algebraMap A (LocalizedBorelLoopCohomology F ℂ) s * v := by
      intro s v
      exact (Algebra.commutes s v).symm
    rw [hcomm, ← hscalar]
  rw [hVraw]
  rw [show Polynomial.C (∑ i : Fin (t + 1),
        ordinaryToBorelCohomology F htriv (u i) *
          (-borelLambda F ℂ) ^ (t - i.val)) =
      ∑ i : Fin (t + 1), Polynomial.C
        (ordinaryToBorelCohomology F htriv (u i) *
          (-borelLambda F ℂ) ^ (t - i.val)) by
    exact map_sum Polynomial.C _ _]
  rw [map_sum (borelLoopToRational F), Finset.sum_congr rfl fun i _ => hterm i]

/-- Vanishing of a pure-degree localized integral when the degree is below the top degree. -/
theorem trivialAction_localized_integral_pure_lt
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (N : ℕ)
    (INT : LocalizedBorelLoopCohomology F ℂ →ₗ[A] A)
    (ordInt : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] ℂ)
    (hINT : ∀ (a : A) (x : OrdinaryCohomologyRing F ℂ),
      INT (trivialActionLocalizedHom F htriv (a ⊗ₜ[ℂ] x)) = a * algebraMap ℂ A (ordInt x))
    (hzero : ∀ {k : ℕ} (_ : k ≠ 2 * N)
      (α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      ordInt (DirectSum.of (fun j : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k α) = 0)
    (t : ℕ) (ht : t < N) (V : BorelCohomologyRing F ℂ)
    (hV : V = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * t) (V (2 * t))) :
    INT (borelLoopToRational F (Polynomial.C V)) = 0 := by
  obtain ⟨u, hu, -, hVexp⟩ := borelLoopToRational_C_pure_expansion F htriv t V hV
  rw [hVexp, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hINT]
  have hui : ordInt (u i) = 0 := by
    obtain ⟨α, hα⟩ := hu i
    rw [hα]
    exact hzero (by have := i.isLt; omega) α
  rw [hui, map_zero, mul_zero]

/-- Value of a pure top-degree localized integral; its coefficient of the equivariant parameter
is read from the polynomial presentation of the class. -/
theorem trivialAction_localized_integral_pure_top
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (N : ℕ)
    (INT : LocalizedBorelLoopCohomology F ℂ →ₗ[A] A)
    (ordInt : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] ℂ)
    (hINT : ∀ (a : A) (x : OrdinaryCohomologyRing F ℂ),
      INT (trivialActionLocalizedHom F htriv (a ⊗ₜ[ℂ] x)) = a * algebraMap ℂ A (ordInt x))
    (hzero : ∀ {k : ℕ} (_ : k ≠ 2 * N)
      (α : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      ordInt (DirectSum.of (fun j : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k α) = 0)
    (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+*
      BorelCohomologyRing F ℂ)
    (heC : ∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F htriv a)
    (heX : e Polynomial.X = borelLambda F ℂ)
    (V : BorelCohomologyRing F ℂ)
    (hV : V = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * N) (V (2 * N))) :
    INT (borelLoopToRational F (Polynomial.C V)) =
      algebraMap ℂ A (ordInt ((e.symm V).coeff 0)) := by
  obtain ⟨u, hu, hVraw, hVexp⟩ :=
    borelLoopToRational_C_pure_expansion F htriv N V hV
  have hcoeff : (e.symm V).coeff 0 = u ⟨N, Nat.lt_succ_self N⟩ := by
    have hnegstep : ∀ k : ℕ,
        (e (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) ((-1 : ℂ) ^ k)))) =
          (algebraMap ℂ (BorelCohomologyRing F ℂ) ((-1 : ℂ) ^ k)) := by
      intro k
      rw [heC]
      exact (ordinaryToBorelCohomology F htriv).commutes ((-1 : ℂ) ^ k)
    have hnegpow : ∀ k : ℕ,
        algebraMap ℂ (BorelCohomologyRing F ℂ) ((-1 : ℂ) ^ k) *
            (borelLambda F ℂ) ^ k = (-borelLambda F ℂ) ^ k := by
      intro k
      rw [map_pow]
      have hcomm : Commute (algebraMap ℂ (BorelCohomologyRing F ℂ) (-1 : ℂ))
          (borelLambda F ℂ) := Algebra.commutes (-1 : ℂ) _
      have hnegone : algebraMap ℂ (BorelCohomologyRing F ℂ) (-1 : ℂ) =
          (-1 : BorelCohomologyRing F ℂ) := by simp
      rw [← hcomm.mul_pow, hnegone, neg_one_mul]
    have hsymm : e.symm V = ∑ i : Fin (N + 1),
        Polynomial.C (u i) *
          Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)
            ((-1 : ℂ) ^ (N - i.val))) *
          Polynomial.X ^ (N - i.val) := by
      apply e.injective
      rw [e.apply_symm_apply, hVraw, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hXpow : e (Polynomial.X ^ (N - i.val)) =
          (borelLambda F ℂ) ^ (N - i.val) := by
        rw [map_pow, heX]
      rw [map_mul, map_mul, hXpow, hnegstep, heC, mul_assoc, hnegpow]
    let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    rw [hsymm]
    rw [Polynomial.finsetSum_coeff]
    have hsingle : (∑ i : Fin (N + 1),
        (Polynomial.C (u i) *
          Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) ((-1 : ℂ) ^ (N - i.val))) *
          Polynomial.X ^ (N - i.val)).coeff 0) =
        (Polynomial.C (u iN) *
          Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) ((-1 : ℂ) ^ (N - N))) *
          Polynomial.X ^ (N - N)).coeff 0 := by
      refine Finset.sum_eq_single iN ?_ ?_
      · intro i _ hi
        have hne : N - i.val ≠ 0 := by
          have := i.isLt
          have hne' : i.val ≠ N := fun h => hi (Fin.ext h)
          omega
        rw [← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
        have h0 : (0 : ℕ) ≠ N - i.val := Ne.symm hne
        simp [h0]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hsingle]
    simp
    rfl
  rw [hVexp, map_sum]
  have hterm : ∀ i : Fin (N + 1),
      INT (trivialActionLocalizedHom F htriv
        (((-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) ^ (N - i.val)) ⊗ₜ[ℂ]
          u i)) =
        if i.val = N then algebraMap ℂ A (ordInt (u i)) else 0 := by
    intro i
    rw [hINT]
    by_cases hi : i.val = N
    · rw [hi, Nat.sub_self, pow_zero, one_mul]
      simp
    · rw [ite_eq_right hi]
      have hui : ordInt (u i) = 0 := by
        obtain ⟨α, hα⟩ := hu i
        rw [hα]
        exact hzero (by have := i.isLt; omega) α
      rw [hui, map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  rw [Finset.sum_eq_single iN]
  · simp [hcoeff, iN]
  · intro i _ hi
    have hne : i.val ≠ N := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The localized image of a constant class multiplied by a power of `-λ` is the scalar
`(-λ)^k` times the localized image of the class. -/
theorem borelLoopToRational_C_mul_neg_lambda_pow
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (a : BorelCohomologyRing F ℂ) (k : ℕ) :
    borelLoopToRational F (Polynomial.C (a * (-borelLambda F ℂ) ^ k)) =
      algebraMap A (LocalizedBorelLoopCohomology F ℂ)
          ((-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) ^ k) *
        borelLoopToRational F (Polynomial.C a) := by
  have hlam : localizedLambda F = algebraMap A (LocalizedBorelLoopCohomology F ℂ)
      (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) := by
    rw [localizedLambda_def]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) A
      (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.X true)).symm
  rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, borelLoopToRational_mul,
    borelLoopToRational_pow, map_neg, borelLoopToRational_C_lambda, hlam]
  rw [show -(algebraMap A (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true))) =
      algebraMap A (LocalizedBorelLoopCohomology F ℂ)
        (-algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X true)) by rw [map_neg]]
  rw [← map_pow]
  exact (Algebra.commutes _ _).symm

/-- A pure odd-degree localized integral vanishes by parity invariance. -/
theorem trivialAction_localized_integral_pure_odd_zero
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (INT : LocalizedBorelLoopCohomology F ℂ →ₗ[A] A)
    (hINT_par : ∀ u, INT (localizedBorelLoopParity F u) = INT u)
    (d : ℕ) (hd : Odd d) (V : BorelCohomologyRing F ℂ)
    (hV : V = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d (V d)) :
    INT (borelLoopToRational F (Polynomial.C V)) = 0 := by
  have hbp : borelLoopParity F (Polynomial.C V) = -Polynomial.C V := by
    rw [borelLoopParity_apply]
    rw [show Polynomial.map (borelCohomologyParity F).toRingHom (Polynomial.C V) =
        Polynomial.C (borelCohomologyParity F V) by simp]
    rw [hV, borelCohomologyParity_of, hd.neg_one_pow, neg_one_smul, ← hV]
    rw [Polynomial.C_neg]
  have hpar : localizedBorelLoopParity F (borelLoopToRational F (Polynomial.C V)) =
      -borelLoopToRational F (Polynomial.C V) := by
    rw [borelLoopToRational_apply, localizedBorelLoopParity_tmul, hbp, TensorProduct.tmul_neg]
  have h := congrArg INT hpar
  rw [map_neg, hINT_par] at h
  have hplus : INT (borelLoopToRational F (Polynomial.C V)) +
      INT (borelLoopToRational F (Polynomial.C V)) = 0 := by
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have h2 : (2 : ℂ) • INT (borelLoopToRational F (Polynomial.C V)) = 0 := by
    rw [show (2 : ℂ) • INT (borelLoopToRational F (Polynomial.C V)) =
        INT (borelLoopToRational F (Polynomial.C V)) +
          INT (borelLoopToRational F (Polynomial.C V)) by
      rw [two_smul]]
    exact hplus
  have h3 := congrArg (fun y : A => (2 : ℂ)⁻¹ • y) h2
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h3
  exact h3

/-- Ordinary integration over a compact oriented manifold via cap with the top class and
evaluation of the degree-zero unit. -/
theorem ordinaryComplexIntegral_eq_zero_kronecker_cap
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {b : ℕ}
    [ChartedSpace (Fin b → ℝ) Y] [CompactSpace Y]
    (o : TauCeti.HomologicalOrientation Y (Fin b → ℝ) b)
    (alpha : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b) :
    ((TopCat.of Y).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ b alpha).hom
        (coefficientFundamentalClass ℂ b Y o) =
      ((TopCat.of Y).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 0
        (TopCat.singularCohomologyZeroOne (X := TopCat.of Y) (k := ℂ))).hom
        ((complexCoefficientCap (TopCat.of Y) b 0 b (add_zero b) alpha).hom
          (coefficientFundamentalClass ℂ b Y o)) := by
  have h := TopCat.singularCap_comp_singularKronecker (X := TopCat.of Y) ℂ
    (T := ModuleCat.of ℂ ℂ) (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
    (N := ModuleCat.of ℂ ℂ)
    ((λ_ (ModuleCat.of ℂ ℂ)).inv) b 0 b (add_zero b) alpha
    (TopCat.singularCohomologyZeroOne (X := TopCat.of Y) (k := ℂ))
  have h' := congrArg
    (fun f : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) b).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of Y) ⟶ ModuleCat.of ℂ ℂ =>
      f.hom (coefficientFundamentalClass ℂ b Y o)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  have hcup : (TopCat.of Y).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom b 0 b (add_zero b) alpha
      (TopCat.singularCohomologyZeroOne (X := TopCat.of Y) (k := ℂ)) = alpha :=
    TopCat.singularCup_singularCohomologyZeroOne_right (TopCat.of Y) (add_zero b) alpha
  rw [hcup] at h'
  simpa only [complexCoefficientCap] using h'.symm

/-- Ordinary integration over `Z` of a Gysin pushforward equals ordinary integration over `D`. -/
theorem ordinaryComplexIntegral_bettiOrientedGysinPushforward
    {d x : ℕ} {D X : Type}
    [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) :
    ordinaryComplexIntegral X x oX
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) x
          (bettiOrientedGysinPushforward ℂ d x D X oD oX j d x (by omega) α)) =
      ordinaryComplexIntegral D d oD
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type))
          d α) := by
  rw [ordinaryComplexIntegral_of_eq X x oX, ordinaryComplexIntegral_of_eq D d oD]
  rw [ordinaryComplexIntegral_eq_zero_kronecker_cap oX
      (bettiOrientedGysinPushforward ℂ d x D X oD oX j d x (by omega) α),
    ordinaryComplexIntegral_eq_zero_kronecker_cap oD α]
  have hcap := bettiOrientedGysin_cap_deg oD oX j (m := d) (t := x) (r := 0)
    (by omega) (by omega) (by omega) α
  have hcap' : ((complexCoefficientCap (TopCat.of X) x 0 x (add_zero x)
        (bettiOrientedGysinPushforward ℂ d x D X oD oX j d x (by omega) α)).hom
        (coefficientFundamentalClass ℂ x X oX)) =
      (homologyMap ℂ 0 j)
        ((complexCoefficientCap (TopCat.of D) d 0 d (add_zero d) α).hom
          (coefficientFundamentalClass ℂ d D oD)) := by
    simpa only [complexCoefficientCap] using hcap
  rw [hcap']
  have hnat := TopCat.singularKronecker_naturality j ℂ 0
    (TopCat.singularCohomologyZeroOne (X := TopCat.of X) (k := ℂ))
  have hnat' := congrArg
    (fun f : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) 0).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of D) ⟶ ModuleCat.of ℂ ℂ => f.hom
      ((complexCoefficientCap (TopCat.of D) d 0 d (add_zero d) α).hom
        (coefficientFundamentalClass ℂ d D oD))) hnat
  rw [TauCeti.singularCohomologyMap_singularCohomologyZeroOne j] at hnat'
  exact hnat'.symm

/-- The complex dimensions of `X` and its center satisfy `dim X = dim Z + r`. -/
theorem dim_X_eq_dim_center_add
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    TopologicalSpace.dim X.over.left = TopologicalSpace.dim I.subscheme + r := by
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  let : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
      (I.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have : JacobsonSpace I.subscheme :=
    LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
  have hcl : closure (closedPoints I.subscheme) = Set.univ := by
    simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
  obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
    rw [← closure_nonempty_iff, hcl]
    exact Set.univ_nonempty
  have hzX : IsClosed ({I.subschemeι z} : Set X.over.left) := by
    simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
  obtain ⟨m, hmZ, hmX⟩ := hcodim z
  have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := I.subschemeι ≫ X.over.hom) z hz
  have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.over.left :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := X.over.hom) (I.subschemeι z) hzX
  have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
  have hmX' : m + r = TopologicalSpace.dim X.over.left := Nat.cast_injective (hmX.trans hX)
  omega

/-- The value of the negative center normal unit at shift zero is the localization of the
constant Borel class `e = ∑ c_i (Z) (-λ)^{r-i}`. -/
theorem seidelNormalFactorZNegUnit_zero_val_eq_borelLoop
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    (seidelNormalFactorZNegUnit X.over I r hr hcodim g 0).val.val =
      borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C
        (∑ i : Fin (r + 1),
          ordinaryToBorelCohomology (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
              ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i) *
            (-borelLambda (ComplexPoint Zc[X.over, I]) ℂ) ^ (r - i.val))) := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let F := ComplexPoint Zc[X.over, I]
  -- choose the algebraic normal bundle realizing the chosen Grothendieck tuple
  have hN := dim_X_eq_dim_center_add X I r hcodim
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  let : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
      (I.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left - r)
      (I.subschemeι ≫ X.over.hom) := by
    rw [show TopologicalSpace.dim X.over.left - r = TopologicalSpace.dim I.subscheme by omega]
    exact inferInstance
  have hnr : r ≤ TopologicalSpace.dim X.over.left := by omega
  obtain ⟨E, hE, hc⟩ := masterNormalChernClasses_eq_algebraic
    X.over I r hr hcodim (TopologicalSpace.dim X.over.left) hnr g
  obtain ⟨eE⟩ := hE
  have hval := seidelNormalFactorZNegUnit_val_of_iso X.over I r hr hcodim g 0 E eE
  rw [hval]
  -- evaluate `masterNormalFactorZNeg` at zero and rewrite using the chosen tuple
  have hch : (fun i : Fin (r + 1) =>
      algebraicBundleChernClass Zc[X.over, I] r E ℂ
        (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) =
      (masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose := by
    funext i
    exact (hc i).symm
  rw [hch]
  rw [(embedOrdinaryToLocalized_spec).2.1 F r _ 0]
  simp only [Int.cast_zero, zero_smul, add_zero]
  have hembed : ∀ i : Fin (r + 1),
      embedOrdinaryToLocalized F
        ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i) =
        borelLoopToRational F
          (Polynomial.C (ordinaryToBorelCohomology F (fun _ _ => rfl)
            ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i))) := by
    intro i
    rw [(embedOrdinaryToLocalized_spec).1 F
      ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i)]
    exact (borelLoopToRational_C_ordinary (F := F) (htriv := fun _ _ => rfl)
      ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i)).symm
  have hterm : ∀ i : Fin (r + 1),
      embedOrdinaryToLocalized F
          ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i) *
        (-localizedLambda F) ^ (r - i.val) =
        borelLoopToRational F (Polynomial.C
          (ordinaryToBorelCohomology F (fun _ _ => rfl)
              ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i) *
            (-borelLambda F ℂ) ^ (r - i.val))) := by
    intro i
    rw [hembed i, ← borelLoopToRational_C_lambda, ← map_neg, ← borelLoopToRational_pow,
      ← borelLoopToRational_mul]
    congr 1
    simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [← map_sum (borelLoopToRational F)]
  congr 1
  exact (map_sum Polynomial.C
    (fun i : Fin (r + 1) => ordinaryToBorelCohomology F (fun _ _ => rfl)
      ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose i) *
      (-borelLambda F ℂ) ^ (r - i.val)) Finset.univ).symm

/-- The positive center normal unit at shift zero is the localization of the parameter. -/
theorem seidelNormalFactorZPosUnit_zero_val_eq_borelLoop
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0).val.val =
      localizedLambda (ComplexPoint Zc[X.over, I]) := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  rw [seidelNormalFactorZPosUnit_val X.over I r hr hcodim g 0]
  rw [masterNormalFactorZPos_def X.over I 0]
  simp

/-- Multiplying a constant class by `(-λ)^k` multiplies its localized integral by the
corresponding scalar. -/
theorem localized_integral_C_mul_neg_lambda_pow
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (INT : LocalizedBorelLoopCohomology F ℂ →ₗ[A] A)
    (a : BorelCohomologyRing F ℂ) (k : ℕ) :
    INT (borelLoopToRational F (Polynomial.C (a * (-borelLambda F ℂ) ^ k))) =
      algebraMap (MvPolynomial Bool ℂ) A ((-MvPolynomial.X true) ^ k) *
        INT (borelLoopToRational F (Polynomial.C a)) := by
  rw [borelLoopToRational_C_mul_neg_lambda_pow]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 1
  rw [← map_neg (algebraMap (MvPolynomial Bool ℂ) A) (MvPolynomial.X true), ← map_pow]

/-- The positive parameter `λ` of the homogeneous localization is a unit. -/
theorem isUnit_parameter_localization :
    IsUnit (algebraMap (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true)) := by
  classical
  let p : MvPolynomial Bool ℂ := MvPolynomial.X true
  have hp_hom : p.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ true
  have hp_ne : p ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℂ) else 0)) h0
    simp [p] at heval
  have hp_mem :
      p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
  exact IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩

end HodgeAtoms
