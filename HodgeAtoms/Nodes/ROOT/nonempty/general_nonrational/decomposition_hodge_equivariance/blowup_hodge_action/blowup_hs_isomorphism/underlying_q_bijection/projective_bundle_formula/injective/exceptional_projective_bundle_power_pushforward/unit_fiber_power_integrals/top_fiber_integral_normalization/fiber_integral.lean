module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.local_generators_restrict_free
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_singularKronecker_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.fiber_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.coordinate_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.standard_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one.helpers
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances

attribute [local instance] MvPolynomial.gradedAlgebra

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A projective bundle over a projective complex base is projective over `Spec ℂ`. -/
theorem isProjective_projectiveBundle_comp
    {Z : Scheme.{0}} (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsProjective fZ]
    (F : Z.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] :
    AlgebraicGeometry.IsProjective (F.projectiveBundleπ ≫ fZ) := by
  have : AlgebraicGeometry.IsGrothendieckProjective F.projectiveBundleπ :=
    ⟨⟨F, inferInstance, inferInstance, 𝟙 F.projectiveBundle, inferInstance,
      Category.id_comp _⟩⟩
  exact projectiveBundleOverProjectiveComplexScheme (s := fZ) F.projectiveBundleπ

/-- The scheme-theoretic fiber of a projective bundle over a complex point is projective over
`Spec ℂ`. -/
theorem isProjective_fiber_projectiveBundle
    {Z : Scheme.{0}} (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (F : Z.Modules) [F.IsQuasicoherent]
    (hProj : AlgebraicGeometry.IsProjective (F.projectiveBundleπ ≫ fZ))
    (z : ComplexPoint (Over.mk fZ)) :
    AlgebraicGeometry.IsProjective (Limits.pullback.snd F.projectiveBundleπ z.left) := by
  let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (F.projectiveBundleπ ≫ fZ)
  let Dz : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (Limits.pullback.snd F.projectiveBundleπ z.left)
  let izOver : Dz ⟶ YD :=
    Over.homMk (Limits.pullback.fst F.projectiveBundleπ z.left) (by
      have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
      dsimp [Dz, YD]
      rw [← Category.assoc, Limits.pullback.condition, Category.assoc, hz]
      exact Category.comp_id _)
  haveI : IsProjective YD.hom := hProj
  have : IsClosedImmersion z.left :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id fZ z.left (Over.w z)
  have : IsClosedImmersion izOver.left :=
    inferInstanceAs (IsClosedImmersion (Limits.pullback.fst F.projectiveBundleπ z.left))
  obtain ⟨P⟩ := (inferInstance : IsProjective YD.hom).nonempty_presentation
  have : IsClosedImmersion P.immersion := P.isClosedImmersion
  have : IsClosedImmersion (izOver.left ≫ P.immersion) :=
    IsClosedImmersion.comp izOver.left P.immersion
  exact ⟨⟨{
    ambientDimension := P.ambientDimension
    immersion := izOver.left ≫ P.immersion
    immersion_toBase :=
      (Category.assoc _ _ _).trans
        ((congrArg (izOver.left ≫ ·) P.immersion_toBase).trans (Over.w izOver))
  }⟩⟩

/-- The fibre integral of the top power of the hyperplane class on the fibre of the projective
bundle of a finite locally free module over a complex projective scheme is one. -/
theorem projective_bundle_fiber_integral_eq_one
    {Z : Scheme.{0}}
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral Z]
    [Smooth fZ] [IsProjective fZ] [FiniteType fZ] [QuasiCompact fZ]
    (N : Z.Modules) (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (r : ℕ) (hr : 1 ≤ r)
    (hrankN : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r)))
    (hF : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual N))
    (hrankF : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual N) ≅
        SheafOfModules.free (ULift.{0} (Fin r))))
    (z : ComplexPoint (Over.mk fZ)) :
    let F : Z.Modules := SheafOfModules.dual N
    letI : F.IsQuasicoherent :=
      letI D : SheafOfModules Z.ringCatSheaf := F
      haveI : D.IsLocallyFree := hF.1
      inferInstanceAs D.IsQuasicoherent
    letI : F.IsFinitePresentation := hF.2
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
    let pbl := projectiveBundleOfLines Z N hN r hr (fun x => by
      obtain ⟨U, hxU, hIso⟩ := hrankN x
      exact ⟨U, hxU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf F.projectiveBundle := pbl.2
    let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (F.projectiveBundleπ ≫ fZ)
    let dZ : ℕ := TopologicalSpace.dim ↥Z
    letI : SmoothOfRelativeDimension dZ fZ :=
      SmoothOfRelativeDimension.of_isIntegral fZ
    letI : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ :=
      projectiveBundle_smoothOfRelativeDimension F r hr hrankF
    letI : IsProjective YD.hom :=
      isProjective_projectiveBundle_comp fZ F
    letI : SmoothOfRelativeDimension (r - 1 + dZ) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_comp (n := r - 1) (m := dZ)
        (f := F.projectiveBundleπ) fZ
    letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
    letI : SecondCountableTopology (ComplexPoint YD) :=
      generalAnalyticLineBundle_finite_type_second_countable YD
    let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
    let pInt : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
      (cochainModelComparison ℤ TD 2).hom
        (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1)
    let pQ : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap TD 2).hom pInt
    let Dz : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (Limits.pullback.snd F.projectiveBundleπ z.left)
    let izOver : Dz ⟶ YD :=
      Over.homMk (Limits.pullback.fst F.projectiveBundleπ z.left) (by
        have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
        dsimp [Dz, YD]
        rw [← Category.assoc, Limits.pullback.condition, Category.assoc, hz]
        exact Category.comp_id _)
    letI : SmoothOfRelativeDimension (r - 1) Dz.hom :=
      inferInstanceAs
        (SmoothOfRelativeDimension (r - 1) (Limits.pullback.snd F.projectiveBundleπ z.left))
    letI : IsProjective Dz.hom :=
      isProjective_fiber_projectiveBundle fZ F
        (isProjective_projectiveBundle_comp fZ F) z
    letI : T2Space (ComplexPoint Dz) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint Dz) := IsProjective.complexPoint_compactSpace
    let TDz : TopCat.{0} := TopCat.of (ComplexPoint Dz)
    let izTop : TDz ⟶ TD := TopCat.ofHom (Point.continuousMap izOver)
    let hOriDz := complexChartTauOrientation (r - 1) (ComplexPoint Dz)
    letI : ChartedSpace (Fin (2 * (r - 1)) → ℝ) (ComplexPoint Dz) := hOriDz.choose
    let oDz : TauCeti.HomologicalOrientation (ComplexPoint Dz) (Fin (2 * (r - 1)) → ℝ)
        (2 * (r - 1)) := hOriDz.choose_spec.choose
    let pRestr : TDz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) izTop 2).hom pQ
    let pRestrPowTau :
        TDz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * (r - 1)) :=
      (singularCohomologyCupPower TDz pRestr).1 (r - 1)
    let pRestrPow : Cohomology ℚ TDz (2 * (r - 1)) :=
      (cochainModelComparison ℚ TDz (2 * (r - 1))).inv.hom pRestrPowTau
    cohomologyEquivDualHomology ℚ TDz (2 * (r - 1)) pRestrPow
      (coefficientFundamentalClass ℚ (2 * (r - 1)) (ComplexPoint Dz) oDz) = 1 := by
  let dZ : ℕ := TopologicalSpace.dim ↥Z
  haveI : N.IsLocallyFree := hN.1
  haveI : N.IsFinitePresentation := hN.2
  let F : Z.Modules := SheafOfModules.dual N
  letI : F.IsQuasicoherent :=
    letI D : SheafOfModules Z.ringCatSheaf := F
    haveI : D.IsLocallyFree := hF.1
    inferInstanceAs D.IsQuasicoherent
  have : F.IsFinitePresentation := hF.2
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk fZ
  let pbl := projectiveBundleOfLines Z N hN r hr (fun x => by
    obtain ⟨U, hxU, hIso⟩ := hrankN x
    exact ⟨U, hxU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
  let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf F.projectiveBundle := pbl.2
  let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (F.projectiveBundleπ ≫ fZ)
  haveI : IsProjective YD.hom :=
    isProjective_projectiveBundle_comp fZ F
  haveI : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ :=
    projectiveBundle_smoothOfRelativeDimension F r hr hrankF
  haveI : SmoothOfRelativeDimension dZ fZ :=
    SmoothOfRelativeDimension.of_isIntegral fZ
  haveI : SmoothOfRelativeDimension (r - 1 + dZ) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp (n := r - 1) (m := dZ)
      (f := F.projectiveBundleπ) fZ
  haveI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  haveI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  haveI : SecondCountableTopology (ComplexPoint YD) :=
    generalAnalyticLineBundle_finite_type_second_countable YD
  let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
  let pInt : TD.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
    (cochainModelComparison ℤ TD 2).hom
      (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1)
  let pQ : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (integralCoefficientMap TD 2).hom pInt
  let Dz : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (Limits.pullback.snd F.projectiveBundleπ z.left)
  let izOver : Dz ⟶ YD :=
    Over.homMk (Limits.pullback.fst F.projectiveBundleπ z.left) (by
      have hz : z.left ≫ fZ = 𝟙 _ := Over.w z
      dsimp [Dz, YD]
      rw [← Category.assoc, Limits.pullback.condition, Category.assoc, hz]
      exact Category.comp_id _)
  haveI : SmoothOfRelativeDimension (r - 1) Dz.hom :=
    inferInstanceAs
      (SmoothOfRelativeDimension (r - 1) (Limits.pullback.snd F.projectiveBundleπ z.left))
  haveI : IsProjective Dz.hom :=
    isProjective_fiber_projectiveBundle fZ F
      (isProjective_projectiveBundle_comp fZ F) z
  haveI : T2Space (ComplexPoint Dz) := IsProjective.complexPoint_t2Space
  haveI : CompactSpace (ComplexPoint Dz) := IsProjective.complexPoint_compactSpace
  let TDz : TopCat.{0} := TopCat.of (ComplexPoint Dz)
  let izTop : TDz ⟶ TD := TopCat.ofHom (Point.continuousMap izOver)
  let hOriDz := complexChartTauOrientation (r - 1) (ComplexPoint Dz)
  letI : ChartedSpace (Fin (2 * (r - 1)) → ℝ) (ComplexPoint Dz) := hOriDz.choose
  let oDz : TauCeti.HomologicalOrientation (ComplexPoint Dz) (Fin (2 * (r - 1)) → ℝ)
      (2 * (r - 1)) := hOriDz.choose_spec.choose
  let pRestr : TDz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) izTop 2).hom pQ
  let pRestrPowTau :
      TDz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * (r - 1)) :=
    (singularCohomologyCupPower TDz pRestr).1 (r - 1)
  let pRestrPow : Cohomology ℚ TDz (2 * (r - 1)) :=
    (cochainModelComparison ℚ TDz (2 * (r - 1))).inv.hom pRestrPowTau
  change cohomologyEquivDualHomology ℚ TDz (2 * (r - 1)) pRestrPow
      (coefficientFundamentalClass ℚ (2 * (r - 1)) (ComplexPoint Dz) oDz) = 1
  obtain ⟨hrankz, θ, hθ_snd, -, ⟨hO1iso⟩⟩ := fiber_iso YZ N hN r hr hrankN z
  haveI : N.IsLocallyFree := hN.1
  haveI : N.IsFinitePresentation := hN.2
  let Ez : (Spec (CommRingCat.of ℂ)).Modules := (Scheme.Modules.pullback z.left).obj N
  have hEz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ)) Ez :=
    ⟨Scheme.Modules.isLocallyFree_pullback z.left N,
      Scheme.Modules.isFinitePresentation_pullback z.left N⟩
  haveI : Ez.IsLocallyFree := hEz.1
  haveI : Ez.IsFinitePresentation := hEz.2
  let Fz : (Spec (CommRingCat.of ℂ)).Modules := SheafOfModules.dual Ez
  have hFz : Scheme.Modules.isFiniteLocallyFree _ Fz := by
    have : Ez.IsLocallyFree := hEz.1
    have : Ez.IsFinitePresentation := hEz.2
    exact _root_.SheafOfModules.isFiniteLocallyFree_ihom_unit
      (R := (Spec (CommRingCat.of ℂ)).sheaf) Ez
  letI : Fz.IsQuasicoherent :=
    letI D : SheafOfModules (Spec (CommRingCat.of ℂ)).ringCatSheaf := Fz
    haveI : D.IsLocallyFree := hFz.1
    inferInstanceAs D.IsQuasicoherent
  have : Fz.IsFinitePresentation := hFz.2
  -- the standard point of the one-point space `Spec ℂ`
  haveI : Unique (PrimeSpectrum (CommRingCat.of ℂ)) := inferInstance
  have x0 : Spec (CommRingCat.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U, hxU, ⟨eU⟩⟩ := hrankz x0
  have hUtop : U = ⊤ := by
    ext y
    have hy : y = x0 := Subsingleton.elim y x0
    rw [hy]
    exact iff_of_true hxU (Set.mem_univ x0)
  have e2 : (Scheme.Modules.pullback (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι).obj Ez ≅
      SheafOfModules.free (Fin r) :=
    ((Scheme.Modules.restrictFunctorIsoPullback
        (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι).app Ez).symm ≪≫ (hUtop ▸ eU)
  let tI := Scheme.topIso (Spec (CommRingCat.of ℂ))
  have e3 : (Scheme.Modules.pullback tI.inv).obj
      ((Scheme.Modules.pullback tI.hom).obj Ez) ≅ Ez :=
    (Scheme.Modules.pullbackComp tI.inv tI.hom).app Ez ≪≫
      (Scheme.Modules.pullbackCongr tI.inv_hom_id).app Ez ≪≫
      (Scheme.Modules.pullbackId _).app Ez
  have e4 : (Scheme.Modules.pullback tI.inv).obj
      ((Scheme.Modules.pullback tI.hom).obj Ez) ≅
      (Scheme.Modules.pullback tI.inv).obj (SheafOfModules.free (Fin r)) :=
    (Scheme.Modules.pullback tI.inv).mapIso (by
      rw [Scheme.topIso_hom]
      exact e2)
  have e5 : (Scheme.Modules.pullback tI.inv).obj
      (SheafOfModules.free (Fin r)) ≅ SheafOfModules.free (Fin r) :=
    SheafOfModules.pullbackObjFreeIso _ (Fin r)
  have tE : Ez ≅ SheafOfModules.free (Fin r) := e3.symm ≪≫ e4 ≪≫ e5
  let EzFlf : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)) :=
    ⟨Ez, hEz⟩
  let trivialE : Ez ≅ SheafOfModules.free (ULift.{0} (Fin r)) :=
    tE ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm
  let trivialEz : EzFlf ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free (Spec (CommRingCat.of ℂ))
        (ULift.{0} (Fin r)) :=
    ObjectProperty.isoMk _ trivialE
  let trivialFz : Fz ≅ SheafOfModules.free (ULift.{0} (Fin r)) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ))).ι.mapIso
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualFunctor.mapIso trivialEz.symm.op ≪≫
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeIsoDual
          (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).symm)
  have hrankFz : ∀ x : Spec (CommRingCat.of ℂ),
      ∃ U : (Spec (CommRingCat.of ℂ)).Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj Fz ≅
          SheafOfModules.free (ULift.{0} (Fin r))) := by
    intro x
    refine ⟨⊤, trivial, ⟨?_⟩⟩
    exact (Scheme.Modules.restrictFunctorIsoPullback
        (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι).app Fz ≪≫
      (Scheme.Modules.pullback (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι).mapIso trivialFz ≪≫
      SheafOfModules.pullbackObjFreeIso _ (ULift.{0} (Fin r))
  have hr1 : 1 ≤ r := hr
  have hrw : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  let eULift : ULift.{0} (Fin r) ≃ ULift.{0} (Fin (r - 1 + 1)) :=
    Equiv.cast (congrArg ULift (congrArg Fin hrw.symm))
  let trivialFz' : Fz ≅ SheafOfModules.free (ULift.{0} (Fin (r - 1 + 1))) :=
    trivialFz ≪≫ SheafOfModules.freeCongr eULift
  -- the standard model: Dz' is the projective bundle of the trivialized Fz
  let Dz' : Over (Spec (CommRingCat.of ℂ)) := Over.mk Fz.projectiveBundleπ
  haveI : IsGrothendieckProjective Fz.projectiveBundleπ := by
    exact ⟨⟨Fz, inferInstance, inferInstance, 𝟙 Fz.projectiveBundle, inferInstance,
      Category.id_comp _⟩⟩
  have hSpec : IsProjective (𝟙 (Spec (CommRingCat.of ℂ))) := complexSpecIdentity_isProjective
  have hProjFz : IsProjective (Fz.projectiveBundleπ ≫ 𝟙 (Spec (CommRingCat.of ℂ))) :=
    projectiveBundleOverProjectiveComplexScheme (s := 𝟙 (Spec (CommRingCat.of ℂ)))
      Fz.projectiveBundleπ
  rw [Category.comp_id] at hProjFz
  haveI : IsProjective Dz'.hom := hProjFz
  haveI : SmoothOfRelativeDimension (r - 1) Dz'.hom :=
    projectiveBundle_smoothOfRelativeDimension Fz r (by omega) hrankFz
  have hPInt : IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ)) := by
    have hX : MvPolynomial.X ⟨0, by omega⟩ ∈
        MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ _)
    have hIrr : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ) ≠ ⊥ := by
      intro hbot
      have hmem : MvPolynomial.X ⟨0, by omega⟩ ∈
          HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ) :=
        HomogeneousIdeal.mem_irrelevant_of_mem
          (MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ) Nat.one_pos hX
      rw [hbot] at hmem
      have h0 : MvPolynomial.X ⟨0, by omega⟩ ∈
          (⊥ : Ideal (MvPolynomial (Fin (r - 1 + 1)) ℂ)) := by
        have hto := (HomogeneousIdeal.mem_iff (I := ⊥)).mpr hmem
        rwa [HomogeneousIdeal.toIdeal_bot] at hto
      exact MvPolynomial.X_ne_zero _ (Ideal.mem_bot.mp h0)
    exact AlgebraicGeometry.Proj.isIntegral_of_isDomain _ hIrr
  haveI := hPInt
  obtain ⟨Φ, hΦ, ⟨t⟩⟩ := exists_projectiveBundle_coordinateIso ℂ (r - 1 + 1) Fz trivialFz'
  have hProj : IsProjective Dz'.hom := hProjFz
  haveI : IsIntegral Dz'.left := IsIntegral.of_isIso Φ.hom
  haveI : IsIntegral Fz.projectiveBundle := IsIntegral.of_isIso Φ.hom
  haveI : T2Space (ComplexPoint Dz') := IsProjective.complexPoint_t2Space
  haveI : SecondCountableTopology (ComplexPoint Dz') :=
    generalAnalyticLineBundle_finite_type_second_countable Dz'
  let e : Dz' ≅ Dz := Over.isoMk θ hθ_snd
  haveI : AlgebraicGeometry.IsIntegral Dz.left :=
    @IsIntegral.of_isIso _ _ (inferInstanceAs (IsIntegral Fz.projectiveBundle)) θ.hom
      (Iso.isIso_hom θ)
  let jOver : Dz' ⟶ YD := e.hom ≫ izOver
  let jTop : TopCat.of (ComplexPoint Dz') ⟶ TD := TopCat.ofHom (Point.continuousMap jOver)
  let Sbar := HodgeAtoms.Stack.schemeTautologicalO1
    (HodgeAtoms.Stack.dualQuasicoherent ⟨N, hN⟩)
  let fiberO1' : TauCeti.AlgebraicGeometry.InvertibleSheaf Dz'.left :=
    HodgeAtoms.Stack.schemeTautologicalO1
      (HodgeAtoms.Stack.dualQuasicoherent ⟨Ez, hEz⟩)
  obtain ⟨dd⟩ := ChernOpOne.invertible_doubleDual_iso F.projectiveBundle Sbar
  have ddInv : O1 ≅ Sbar :=
    ObjectProperty.isoMk _ (show O1.obj ≅ Sbar.obj from by
      change (Sbar.dual.dual).obj ≅ Sbar.obj
      exact dd.symm)
  have hjleft : jOver.left = θ.hom ≫ pullback.fst F.projectiveBundleπ z.left := rfl
  have h01' : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jOver.left).obj Sbar ≅
      fiberO1' := by
    rw [hjleft]
    exact hO1iso
  let eLL' : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jOver.left).obj O1 ≅ fiberO1' :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jOver.left).mapIso ddInv ≪≫ h01'
  -- transport the fundamental class to Dz'
  have hkron := rationalHodgeTauCetiKroneckerComparison TDz (2 * (r - 1)) pRestrPow
    (coefficientFundamentalClass ℚ (2 * (r - 1)) (ComplexPoint Dz) oDz)
  rw [hkron]
  have hp : (cochainModelComparison ℚ TDz (2 * (r - 1))).hom pRestrPow = pRestrPowTau := by
    change (cochainModelComparison ℚ TDz (2 * (r - 1))).hom
      ((cochainModelComparison ℚ TDz (2 * (r - 1))).inv.hom pRestrPowTau) = pRestrPowTau
    rw [← ModuleCat.comp_apply, (cochainModelComparison ℚ TDz (2 * (r - 1))).inv_hom_id]
    rfl
  rw [hp]
  have hcoeff : rationalFundamentalClass (r - 1) Dz =
      coefficientFundamentalClass ℚ (2 * (r - 1)) (ComplexPoint Dz) oDz :=
    rationalFundamentalClass_eq_coeff (r - 1) Dz
  rw [← hcoeff]
  have hmapiso := rationalFundamentalClass_map_iso (r - 1) Dz' Dz e
  rw [← hmapiso]
  change (TDz.singularKronecker ℚ (2 * (r - 1))
    ((singularCohomologyCupPower TDz
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) izTop 2).hom pQ)).1 (r - 1))).hom
    (homologyMap ℚ (2 * (r - 1)) (complexAnalytification.map e.hom)
      (rationalFundamentalClass (r - 1) Dz')) = 1
  rw [singularCohomologyCupPower_singularKronecker_map izTop pQ (r - 1)
    (homologyMap ℚ (2 * (r - 1)) (complexAnalytification.map e.hom)
      (rationalFundamentalClass (r - 1) Dz'))]
  have hji : homologyMap ℚ (2 * (r - 1)) jTop (rationalFundamentalClass (r - 1) Dz') =
      homologyMap ℚ (2 * (r - 1)) izTop
        (homologyMap ℚ (2 * (r - 1)) (complexAnalytification.map e.hom)
          (rationalFundamentalClass (r - 1) Dz')) := by
    have h1 : jTop = complexAnalytification.map e.hom ≫ izTop := by
      change TopCat.ofHom (Point.continuousMap (e.hom ≫ izOver)) =
        complexAnalytification.map e.hom ≫ TopCat.ofHom (Point.continuousMap izOver)
      rw [show TopCat.ofHom (Point.continuousMap izOver) =
          complexAnalytification.map izOver from rfl]
      change complexAnalytification.map (e.hom ≫ izOver) =
        complexAnalytification.map e.hom ≫ complexAnalytification.map izOver
      exact Functor.map_comp complexAnalytification e.hom izOver
    rw [h1]
    have hcomp := congrArg (fun L => L (rationalFundamentalClass (r - 1) Dz'))
      (homologyMap_comp ℚ (2 * (r - 1)) (complexAnalytification.map e.hom) izTop)
    exact hcomp
  have hz : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (2 * (r - 1))).obj
      (ModuleCat.of ℚ ℚ)).map izTop).hom
      (homologyMap ℚ (2 * (r - 1)) (complexAnalytification.map e.hom)
        (rationalFundamentalClass (r - 1) Dz')) =
      homologyMap ℚ (2 * (r - 1)) izTop
        (homologyMap ℚ (2 * (r - 1)) (complexAnalytification.map e.hom)
          (rationalFundamentalClass (r - 1) Dz')) := rfl
  rw [hz, ← hji]
  change (TD.singularKronecker ℚ (2 * (r - 1))
      ((singularCohomologyCupPower TD pQ).1 (r - 1))).hom
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (2 * (r - 1))).obj
      (ModuleCat.of ℚ ℚ)).map jTop).hom
        (rationalFundamentalClass (r - 1) Dz')) = 1
  rw [← singularCohomologyCupPower_singularKronecker_map jTop pQ (r - 1)
    (rationalFundamentalClass (r - 1) Dz')]
  let TDz' : TopCat.{0} := TopCat.of (ComplexPoint Dz')
  let q : TDz'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) jTop 2).hom
      ((integralCoefficientMap TD 2).hom
        ((cochainModelComparison ℤ TD 2).hom
          (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1)))
  let cupQ : TDz'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * (r - 1)) :=
    (singularCohomologyCupPower TDz' q).1 (r - 1)
  change (TDz'.singularKronecker ℚ (2 * (r - 1)) cupQ).hom
    (rationalFundamentalClass (r - 1) Dz') = 1
  dsimp only [cupQ, q, TDz']
  have hforget : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) jTop 2).hom
        ((integralCoefficientMap TD 2).hom
          ((cochainModelComparison ℤ TD 2).hom
            (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1))) =
      ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) jTop 2)).hom
        ((integralCoefficientMap TD 2).hom
          ((cochainModelComparison ℤ TD 2).hom
            (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1))) := rfl
  rw [hforget, ← integralCoefficientMap_cochainModelComparison_natural 2 jTop
    (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1)]
  have hc1 : AlgebraicTopology.Singular.cohomologyMap ℤ 2 jTop
      (algebraicLineBundleFirstChernClass YD (r - 1 + dZ) O1) =
      algebraicLineBundleFirstChernClass Dz' (r - 1)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jOver.left).obj O1) :=
    algebraicLineBundleFirstChernClass_pullback Dz' YD (r - 1) (r - 1 + dZ) jOver O1
  rw [hc1, algebraicLineBundleFirstChernClass_eq_of_iso Dz' (r - 1) eLL']
  have hclose : Nonempty ((Scheme.Modules.pullback Φ.hom).obj fiberO1'.obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r - 1 + 1)) ℂ) 1) := ⟨t⟩
  exact topChernPower_kronecker_eq_one_of_standard (r - 1) Dz' fiberO1' Φ hΦ hclose

end HodgeAtoms
