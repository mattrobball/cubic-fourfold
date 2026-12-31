module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.ModelTheory.Basic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space_homological_cycle_nonzero.projective_top_intersection
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory MonoidalCategory AlgebraicTopology
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The rational homological cycle-class map on `CH₂` of canonical projective four-space is
nonzero. -/
@[blueprint "projective_space_homological_cycle_nonzero"]
theorem projectiveSpaceHomologicalCycleNonzero :
    let X : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))
    letI : AlgebraicGeometry.IsIntegral X.left := by
      change AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
      exact HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 4
    letI : IsProjective X.hom := by
      constructor
      refine ⟨{
        ambientDimension := 4
        immersion := 𝟙 X.left
        immersion_toBase := by simp [X]
      }⟩
    letI : LocallyOfFiniteType X.hom := inferInstance
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    letI : IsLocallyNoetherian X.left :=
      LocallyOfFiniteType.isLocallyNoetherian (X.left ↘ Spec (CommRingCat.of ℂ))
    ∃ c, projectiveCycleClass X 2 c ≠ 0 := by
  intro X
  -- the statement's instances, reintroduced as instance-implicit hypotheses
  haveI : AlgebraicGeometry.IsIntegral X.left := by
    change AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
    exact HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 4
  haveI : IsProjective X.hom := by
    constructor
    refine ⟨{
      ambientDimension := 4
      immersion := 𝟙 X.left
      immersion_toBase := by simp [X]
    }⟩
  haveI : LocallyOfFiniteType X.hom := inferInstance
  haveI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  haveI : IsLocallyNoetherian X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (X.left ↘ Spec (CommRingCat.of ℂ))
  -- the standard extra instances of the projective four-space model
  letI : SmoothOfRelativeDimension 4 X.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 4
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 4 X.hom
  letI : QuasiCompact X.hom := by
    have hXhom : X.hom = ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) := rfl
    rw [hXhom]
    infer_instance
  letI : IsSeparated X.hom := by
    have hXhom : X.hom = ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) := rfl
    rw [hXhom]
    infer_instance
  letI : T2Space (ComplexPoint X) := inferInstance
  letI : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
  have hSep : X.left.IsSeparated := AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated X.hom
  -- the hyperplane line bundle on the model
  let AZ : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin 5) (ULift ℤ)) :=
    MvPolynomial.homogeneousSubmodule (Fin 5) (ULift ℤ)
  let projMap : X.left ⟶ Proj AZ :=
    Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
      (Limits.terminal.from (Proj AZ))
  have hAZinv : TauCeti.SheafOfModules.IsInvertible (R := (Proj AZ).ringCatSheaf)
      (Proj.twistingSheaf AZ 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : Fin 5 => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
      (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top 4) 1
  letI : TauCeti.SheafOfModules.IsInvertible (R := (Proj AZ).ringCatSheaf)
      (Proj.twistingSheaf AZ 1) := hAZinv
  let N : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
    ⟨(Scheme.Modules.pullback projMap).obj (Proj.twistingSheaf AZ 1),
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
        projMap (Proj.twistingSheaf AZ 1)⟩
  letI : (generalAnalyticLineBundle X N).IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X N).1 4
  let T : TopCat := TopCat.of (ComplexPoint X)
  let h : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass X hSep N
  let β : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 :=
    (singularCohomologyCupPower T h).1 2
  -- the point class in CH₄ and its cycle class
  letI : DecidableEq X.left := Classical.decEq _
  let γ : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (4 : ℤ) :=
    TauCeti.AlgebraicGeometry.Chow.cycleClass
      ⟨Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension
          (genericPoint_mem_pointsOfDimension_of_smooth X 4)⟩
  have hpoint : projectiveCycleClass X 4 ((1 : ℚ) ⊗ₜ[ℤ] γ) =
      rationalFundamentalClass 4 X :=
    (integralCycleClass_apply (Y := X) 4 γ).symm.trans
      (integralCycleClass_genericPoint X 4
        (genericPoint_mem_pointsOfDimension_of_smooth X 4))
  -- the model fundamental class used by the projective-space degree computation
  let pToCP : TopCat.of (Projectivization ℂ (Fin 5 → ℂ)) ⟶ T :=
    TopCat.ofHom
      ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 4),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 4)⟩
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
    ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
  let coeff : Z ⟶ res.obj R := ModuleCat.ofHom
    ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)
  let fundRatd : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 4)).obj R).obj T :=
    ((Functor.singularHomologyFunctorObjCompIso res R (2 * 4)).inv.app T).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 4)).map coeff).app T).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 4)).obj Z).map pToCP).hom
          (projectiveChartFundamentalClass 4)))
  -- the top intersection on the model is one
  have hpair : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
      ((singularCohomologyCupPower T h).1 4)).hom fundRatd = 1 := by
    have hh : h = (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom
        (sheafSingularComparisonWithChernClass 4 (ComplexPoint X)
          (generalAnalyticLineBundle X N).Fiber).2) := by
      have h1 := rationalFirstChern_eq_of_constantDimension X 4 hSep N
      rw [algebraicLineBundleFirstChernClass_eq_integralFirstChernClass] at h1
      exact h1
    rw [hh]
    have hmodel := projectiveSpaceHyperplanePowerIntegral 4
    dsimp only at hmodel
    exact hmodel
  have hfundRat : fundRatd ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpair
    exact one_ne_zero hpair.symm
  -- the complex chart orientation of the complex points
  haveI : CompactSpace (ComplexPoint X) :=
    (analytic_manifold_orientation_fundamental_class 4 X).1.1
  haveI : ConnectedSpace (ComplexPoint X) :=
    (analytic_manifold_orientation_fundamental_class 4 X).1.2.1
  let hC := complexChartTauOrientation 4 (ComplexPoint X)
  letI : ChartedSpace (Fin 8 → ℝ) (ComplexPoint X) := Classical.choose hC
  let o : TauCeti.HomologicalOrientation (ComplexPoint X) (Fin 8 → ℝ) 8 :=
    Classical.choose (Classical.choose_spec hC)
  let μ : AlgebraicTopology.Singular.Homology ℚ T 8 :=
    o.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ
  have hμ : TauCeti.IsFundamentalClass μ :=
    o.isFundamentalClass_fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ
  have hμne : μ ≠ 0 :=
    o.fundamentalClassOver_ne_zero (Module.finrank_fin_fun ℝ) ℚ
  -- in top degree every class is a multiple of the fundamental class
  have hexp : ∀ z : AlgebraicTopology.Singular.Homology ℚ T 8,
      z ≠ 0 → ∃ c : ℚ, c ≠ 0 ∧ z = c • μ := by
    intro z hz
    obtain ⟨c, hc, -⟩ := hμ.existsUnique_eq_smul (Module.finrank_fin_fun ℝ) z
    have hc' : z = c • μ := hc
    refine ⟨c, ?_, hc'⟩
    intro h0
    apply hz
    rw [hc', h0, zero_smul]
  have hfund : rationalFundamentalClass 4 X ≠ 0 := by
    haveI : ConnectedSpace X.left := inferInstance
    rw [rationalFundamentalClass_eq_coeff]
    exact hμne
  have htop : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
      ((singularCohomologyCupPower T h).1 4)).hom (rationalFundamentalClass 4 X) ≠ 0 := by
    obtain ⟨r, hr0, hr⟩ := hexp fundRatd hfundRat
    have hker : ∀ z : AlgebraicTopology.Singular.Homology ℚ T 8,
        (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
          ((singularCohomologyCupPower T h).1 4)).hom z = 0 → z = 0 := by
      intro z hz
      obtain ⟨c, hc, -⟩ := hμ.existsUnique_eq_smul (Module.finrank_fin_fun ℝ) z
      have hc' : z = c • μ := hc
      rw [hc', map_smul] at hz
      rcases smul_eq_zero.mp hz with hc0 | hmu
      · rw [hc', hc0, zero_smul]
      · exfalso
        have h2 : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
            ((singularCohomologyCupPower T h).1 4)).hom fundRatd = 0 := by
          rw [hr, map_smul, hmu, smul_zero]
        rw [hpair] at h2
        exact one_ne_zero h2
    intro h0
    exact hfund (hker (rationalFundamentalClass 4 X) h0)
  -- the square of the hyperplane class is the fourth power
  let H : ℕ → Type := fun n => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
  have hcup : T.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 (by omega) β β =
      (singularCohomologyCupPower T h).1 4 := by
    apply DirectSum.of_injective (β := H) 8
    have hAlg := (singularCohomologyCupAlgebra T ℚ).1
    have hMul1 : ∀ (p q n : ℕ) (hpq : p + q = n) (u : H p) (v : H q),
        DirectSum.of H n (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q n hpq u v) =
          DirectSum.of H p u * DirectSum.of H q v := by
      rintro p q _ rfl u v
      exact (hAlg p q u v).symm
    have hPow := (singularCohomologyCupPower T h).2.2.2.1
    rw [hMul1 4 4 8 (by omega) β β, show β = (singularCohomologyCupPower T h).1 2 from rfl,
      hPow 2, hPow 4]
    rw [← pow_add]
  -- Chern cap power pairing identity
  have hcap := ChernPairing.kronecker_cup_chernCapPow (W := X) 4 hSep N 2 2 β γ
  let c : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (2 : ℤ)) :=
    (1 : ℚ) ⊗ₜ[ℤ]
      (ChernOperators.chernCapPow ℂ N.obj 2 (2 : ℤ)
        (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left)
          (show ((2 + 2 : ℕ) : ℤ) = (2 : ℤ) + (2 : ℕ) by omega)) γ))
  refine ⟨c, ?_⟩
  intro hc
  apply htop
  calc (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
        ((singularCohomologyCupPower T h).1 4)).hom (rationalFundamentalClass 4 X)
      = (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 8
          (T.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 (by omega) β β)).hom
          (projectiveCycleClass X 4 ((1 : ℚ) ⊗ₜ[ℤ] γ)) := by
        rw [hcup, hpoint]
    _ = (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 4 β).hom
          (projectiveCycleClass X 2 c) := hcap
    _ = 0 := by rw [hc, map_zero]

end HodgeAtoms
