module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_orientation_diffeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integral_coefficients.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import Other.AlgebraicTopology.LocalHomology.ChartClassHomeomorph
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
import TauCeti.Topology.Category.TopPair
import TauCeti.Topology.OpenPartialHomeomorph.Composition

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)

/-- The complex orientation of a finite Borel stage of a point is the algebraic fundamental class
of the quotient of the standard rank-one stable pair, read in marked coordinates. -/
theorem homologyMap_rationalFundamentalClass_eq_stageOrientation (v d : ℤ) (s : ℕ)
    (hs : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hs
    let Bq := a.pair.quotient
    letI := a.pair.action
    ∀ [AlgebraicGeometry.IsIntegral Bq.left] [IsProjective Bq.hom] [SmoothOfRelativeDimension s Bq.hom]
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
      (_ : ∀ (u : ComplexPoint a.pair.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))))
      (eB : ComplexPoint Bq ≃ₜ borelApproximation PUnit.{1} s)
      (_ : ∀ u, eB (Point.map a.pair.torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit)
      [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
      [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
      (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s))
      (_ : BorelStageComplexOrientation s o),
      homologyMap ℂ (2 * s) (TopCat.ofHom ⟨eB, eB.continuous⟩)
          (qToCHomology _ _ (rationalFundamentalClass s Bq)) =
        coefficientFundamentalClass ℂ (2 * s) (borelApproximation PUnit.{1} s) o := by
  intro a Bq
  let _ := a.pair.action
  intro hIntBq hProjBq hSmoothBq labels coordinates hcoord eB heB hT2 hCompact hChart o ho
  let _ := hIntBq
  let _ := hProjBq
  let _ := hSmoothBq
  let _ := hT2
  let _ := hCompact
  let _ := hChart
  -- Extract the integral fundamental class of `ComplexPoint Bq` from the analytic orientation theorem.
  let hAnalytic := analytic_manifold_orientation_fundamental_class s Bq
  let fundBq : Homology ℤ (TopCat.of (ComplexPoint Bq)) (2 * s) :=
    Classical.choose (ExistsUnique.exists hAnalytic.2.2.2)
  have hfundBq : ∀ (y : ComplexPoint Bq)
      (φ : OpenPartialHomeomorph (ComplexPoint Bq) (Fin s → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (ComplexPoint Bq) →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * s)).hom fundBq =
          chartLocalClass s φ y hy :=
    Classical.choose_spec (ExistsUnique.exists hAnalytic.2.2.2)
  let fB : TopCat.of (ComplexPoint Bq) ⟶ TopCat.of (borelApproximation PUnit.{1} s) :=
    TopCat.ofHom ⟨eB, eB.continuous⟩
  -- Reduce both sides to coefficient change from integral homology to `ℂ`.
  rw [rationalFundamentalClass_eq_analytic_orientation s Bq,
    qToCHomology_generalChainCoefficientChange (TopCat.of (ComplexPoint Bq)) (2 * s) fundBq]
  rw [← (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.2.2.1
    (TopCat.of (ComplexPoint Bq)) (TopCat.of (borelApproximation PUnit.{1} s)) fB (2 * s) fundBq]
  rw [coefficientFundamentalClass_value ℂ (2 * s) (borelApproximation PUnit.{1} s) o]
  congr 1
  -- Show the pushed-forward integral class equals the integral fundamental class of `o`.
  let isoU := TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation PUnit.{1} s)) (2 * s)
  let clsB := isoU.inv (homologyMap ℤ (2 * s) fB fundBq)
  have hclsB : isoU.hom clsB = homologyMap ℤ (2 * s) fB fundBq :=
    ConcreteCategory.congr_hom isoU.inv_hom_id (homologyMap ℤ (2 * s) fB fundBq)
  rw [← hclsB]
  congr 1
  refine eq_fundamentalClass_of_relativeHomologyProjection o clsB fun x => ?_
  rw [hclsB]
  obtain ⟨z, rfl⟩ := eB.surjective x
  let eCp : borelApproximation PUnit.{1} s ≃ₜ TauCeti.ComplexProjectiveSpace s :=
    (finiteModelProjectiveProjection_point_isHomeomorph s).homeomorph _
  let p : TopCat.of (borelApproximation PUnit.{1} s) ⟶
      TopCat.of (TauCeti.ComplexProjectiveSpace s) :=
    TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)
  let h : ComplexPoint Bq ≃ₜ TauCeti.ComplexProjectiveSpace s := eB.trans eCp
  let fPair : pointComplementPair (eB z) ⟶ pointComplementPair (h z) :=
    TopPair.ofSubsetHom p (fun w hw hew => hw (eCp.injective (by simpa [eCp, p, h] using hew)))
  let gPair : pointComplementPair (h z) ⟶ pointComplementPair (eB z) :=
    TopPair.ofSubsetHom (TopCat.ofHom eCp.symm.toContinuousMap)
      (fun w hw hew => hw (by
        have h1 : eCp (eCp.symm w) = eCp (eB z) := congrArg eCp hew
        rw [eCp.apply_symm_apply] at h1
        exact h1))
  have hfg : fPair ≫ gPair = 𝟙 (pointComplementPair (eB z)) := by
    apply TopPair.hom_ext_of_fst
    ext w
    exact eCp.symm_apply_apply w
  have hleft (y : RelativeHomology ℤ (pointComplementPair (eB z)) (2 * s)) :
      relativeHomologyMap ℤ (2 * s) gPair (relativeHomologyMap ℤ (2 * s) fPair y) = y := by
    have hcomp := congrArg (fun L => L y) (relativeHomologyMap_comp ℤ (2 * s) fPair gPair).symm
    rw [hfg] at hcomp
    refine hcomp.trans ?_
    change ((relativeHomologyFunctor ℤ (2 * s)).map (𝟙 _)).hom y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hnat_p (c : Homology ℤ (TopCat.of (borelApproximation PUnit.{1} s)) (2 * s)) :
      (relativeHomologyProjection ℤ (pointComplementPair (h z)) (2 * s)).hom
          (homologyMap ℤ (2 * s) p c) =
        relativeHomologyMap ℤ (2 * s) fPair
          ((relativeHomologyProjection ℤ (pointComplementPair (eB z)) (2 * s)).hom c) := by
    have h1 := congrArg (fun g => HomologicalComplex.homologyMap g (2 * s))
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) fPair)
    simp only [HomologicalComplex.homologyMap_comp] at h1
    exact (ConcreteCategory.congr_hom h1 c).symm
  -- Transport to `CP^s` via `fPair` and compare both sides to `chartLocalClass`.
  refine (hleft _).symm.trans ((congrArg (relativeHomologyMap ℤ (2 * s) gPair) ?_).trans (hleft _))
  refine (hnat_p _).symm.trans (Eq.trans ?_ (hnat_p _))
  let φ : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ) :=
    chartAt (Fin s → ℂ) (h z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (TauCeti.ComplexProjectiveSpace s) :=
    IsManifold.chart_mem_maximalAtlas (h z)
  have hmem : h z ∈ φ.source := mem_chart_source _ (h z)
  -- Right-hand side: `borelStageComplexOrientation_apply`.
  have hRHS : (relativeHomologyProjection ℤ (pointComplementPair (h z)) (2 * s)).hom
        (homologyMap ℤ (2 * s) p (isoU.hom (o.fundamentalClass (Module.finrank_fin_fun ℝ)))) =
      chartLocalClass s φ (h z) hmem :=
    borelStageComplexOrientation_apply s o ho (h z) φ hφ hmem
  rw [hRHS]
  -- Left-hand side: pull back `φ` along `h` to a holomorphic chart on `ComplexPoint Bq`.
  let ψ : OpenPartialHomeomorph (ComplexPoint Bq) (Fin s → ℂ) :=
    h.transOpenPartialHomeomorph φ
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (ComplexPoint Bq) :=
    complexPoint_maximalAtlas_transOpenPartialHomeomorph v d s hs labels eB coordinates
      hcoord heB φ hφ
  have hzmem : z ∈ ψ.source := hmem
  have hcomp_fp : fB ≫ p = TopCat.ofHom ⟨h, h.continuous⟩ := by
    ext w
    rfl
  have hnat_h : (relativeHomologyProjection ℤ (pointComplementPair (h z)) (2 * s)).hom
        (homologyMap ℤ (2 * s) p (homologyMap ℤ (2 * s) fB fundBq)) =
      relativeHomologyMap ℤ (2 * s) (pointComplementHomeomorphPairMap h z)
        ((relativeHomologyProjection ℤ (pointComplementPair z) (2 * s)).hom fundBq) := by
    rw [← LinearMap.comp_apply, ← homologyMap_comp, hcomp_fp]
    have h1 := congrArg (fun g => HomologicalComplex.homologyMap g (2 * s))
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ)
        (pointComplementHomeomorphPairMap h z))
    simp only [HomologicalComplex.homologyMap_comp] at h1
    exact (ConcreteCategory.congr_hom h1 fundBq).symm
  rw [hnat_h, hfundBq z ψ hψ hzmem, chartLocalClass_eq_chartModelEmbedding,
    ← LinearMap.comp_apply, ← relativeHomologyMap_comp,
    chartModelEmbeddingPair_homeomorphTransport, ← chartLocalClass_eq_chartModelEmbedding]
  have hψ_back : h.symm.transOpenPartialHomeomorph ψ = φ :=
    h.symm_transOpenPartialHomeomorph_transOpenPartialHomeomorph φ
  have hcast : ∀ (φ' : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ))
      (_ : φ' = φ) (hmem' : h z ∈ φ'.source),
      chartLocalClass s φ' (h z) hmem' = chartLocalClass s φ (h z) hmem := by
    rintro _ rfl _
    rfl
  exact hcast _ hψ_back _

end HodgeAtoms
