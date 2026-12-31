module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.QuasiCompactBasis
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinateSquare
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.standard_projective_bertini_line.proj_twist_one_stacks_tauceti
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- Positive degree on every normalized component of a genus-zero prestable curve makes each
restricted line bundle very ample. -/
@[blueprint "positive_tree_component_normalizations_very_ample"]
theorem genusZeroCurve_componentNormalizations_veryAmple
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hpos : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L)) :
    ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      IsVeryAmple K g.normalization ((InvertibleSheaf.pullback ν).obj L) := by
  classical
  intro v hv
  dsimp only
  let g := X.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
  haveI : AlgebraicGeometry.IsIntegral g.normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField hv.1.genericPoint
  haveI : Stacks.AlgebraicGeometry.IsNormal g.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField hv.1.genericPoint
  haveI : IsFinite ν :=
    isFinite_fromNormalization_fromSpecResidueField K (X ↘ Spec (.of K)) hv.1.genericPoint
  haveI hProp : IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ (X ↘ Spec (.of K))))
  haveI hRelDim : RelativeDimensionLE 1 (g.normalization ↘ Spec (.of K)) := by
    have h : RelativeDimensionLE (0 + 1) (ν ≫ (X ↘ Spec (.of K))) := inferInstance
    exact h
  haveI hFd1 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K
      (X ↘ Spec (.of K)) hv.1.genericPoint
  have hXunit := genusZeroCurve_structure_sheaf_h1_vanishing hgenus
  have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
    K (X ↘ Spec (.of K)) hXunit hv
  have hO1 : Subsingleton
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) := by
    rw [InvertibleSheaf.trivial_obj]
    exact (Scheme.Modules.subsingleton_cohomology_congr
      (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1).mpr hsub
  -- probes
  have hdimle : topologicalKrullDim g.normalization ≤ 1 :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (g.normalization ↘ Spec (.of K)) ).mp hRelDim
  haveI : AlgebraicGeometry.IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    __ := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K)) }
  obtain ⟨νCE, -, hcurveN, -, -, -⟩ :=
    component_generic_normalization_is_modification K (X ↘ Spec (.of K)) hv
  haveI : g.normalization.IsCurveOver K := hcurveN
  have hdim1 : topologicalKrullDim g.normalization = 1 :=
    Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  haveI : CategoryTheory.IsIso
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (g.normalization ↘ Spec (.of K)).appTop) :=
    Stacks.AlgebraicGeometry.isIso_globalSections_of_isAlgClosed K _
  haveI : Stacks.AlgebraicGeometry.IsCurve K (g.normalization ↘ Spec (.of K)) :=
    { toIsVariety :=
        { toIsIntegral := inferInstance
          toIsSeparated := inferInstance
          toLocallyOfFiniteType := inferInstance
          toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := hdim1 }
  have hreg : Stacks.AlgebraicGeometry.IsRegular g.normalization :=
    (Stacks.AlgebraicGeometry.isRegular_iff_isNormal_of_isCurve K
      (g.normalization ↘ Spec (.of K))).mpr inferInstance
  haveI : Smooth (g.normalization ↘ Spec (.of K)) :=
    Stacks.AlgebraicGeometry.smooth_of_isRegular_of_perfectField K _ hreg
  haveI : AlgebraicGeometry.GeometricallyIrreducible (g.normalization ↘ Spec (.of K)) :=
    Stacks.AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ _
  haveI : AlgebraicGeometry.GeometricallyReduced (g.normalization ↘ Spec (.of K)) :=
    Stacks.AlgebraicGeometry.geometricallyReduced_of_smooth _
  haveI : AlgebraicGeometry.GeometricallyIntegral (g.normalization ↘ Spec (.of K)) :=
    AlgebraicGeometry.GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  have hgen0 : Stacks.AlgebraicGeometry.genus (g.normalization ↘ Spec (.of K)) = 0 := by
    apply Stacks.AlgebraicGeometry.genus_eq_zero_of_isZero
    refine (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup K _ _ 1).mpr ?_
    have hsH : Subsingleton (CategoryTheory.Sheaf.H
        ((SheafOfModules.toSheaf g.normalization.ringCatSheaf).obj
          (SheafOfModules.unit g.normalization.ringCatSheaf)) 1) := hsub
    exact (Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
      g.normalization.ringCatSheaf 1 _).mpr hsH
  have hposv : 1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L) :=
    hpos v hv
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      ((InvertibleSheaf.pullback ν).obj L).obj 1 := by
    obtain ⟨q, hq⟩ := ((InvertibleSheaf.pullback ν).obj L).property.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    haveI : Nonempty (q.generators i).I := hq.basisNonempty i
    haveI : Unique (q.generators i).I :=
      { default := Classical.arbitrary _, uniq := fun j => Subsingleton.elim j _ }
    exact ⟨Equiv.ofUnique _ _⟩
  haveI : Stacks.Ample.IsInvertibleModule g.normalization
      ((InvertibleSheaf.pullback ν).obj L).obj :=
    (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one
      g.normalization ((InvertibleSheaf.pullback ν).obj L).obj).mpr inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible g.normalization.presheaf
      g.normalization.ringCatSheaf.property ((InvertibleSheaf.pullback ν).obj L).obj :=
    Stacks.AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have hdegStacks : 1 ≤ Stacks.AlgebraicGeometry.invertibleCurveDegree K
      (g.normalization ↘ Spec (.of K)) hdimle ((InvertibleSheaf.pullback ν).obj L).obj := by
    rw [HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub hdimle]
    have htriv : Scheme.Modules.eulerCharBelow K g.normalization
          (InvertibleSheaf.trivial g.normalization).obj 2 =
        Scheme.Modules.eulerCharBelow K g.normalization
          (SheafOfModules.unit g.normalization.ringCatSheaf) 2 := by
      rw [InvertibleSheaf.trivial_obj]
      exact Scheme.Modules.eulerCharBelow_congr K
        (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 2
    rw [← htriv, Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two]
    rw [InvertibleSheaf.eulerDegree_eq_finrank_sub] at hposv
    exact hposv
  let S : Stacks.AlgebraicGeometry.CohenMacaulayCurveSituation :=
    { k := K
      X := g.normalization
      f := g.normalization ↘ Spec (.of K)
      dimension_one := hdim1 }
  haveI : AlgebraicGeometry.GeometricallyIntegral S.f :=
    inferInstanceAs (AlgebraicGeometry.GeometricallyIntegral
      (g.normalization ↘ Spec (.of K)))
  have hL : 2 * (Stacks.AlgebraicGeometry.genus S.f : ℤ) + 1 ≤
      Stacks.AlgebraicGeometry.invertibleCurveDegree S.k S.f (le_of_eq S.dimension_one)
        ((InvertibleSheaf.pullback ν).obj L).obj := by
    have h1 : Stacks.AlgebraicGeometry.genus S.f = 0 := hgen0
    have h2 : Stacks.AlgebraicGeometry.invertibleCurveDegree S.k S.f (le_of_eq S.dimension_one)
          ((InvertibleSheaf.pullback ν).obj L).obj =
        Stacks.AlgebraicGeometry.invertibleCurveDegree K (g.normalization ↘ Spec (.of K)) hdimle
          ((InvertibleSheaf.pullback ν).obj L).obj := rfl
    rw [h1, h2]
    simpa using hdegStacks
  have hsurj : Stacks.AlgebraicGeometry.SurjectsOnDegreeTwo (g.normalization ↘ Spec (.of K))
      ((InvertibleSheaf.pullback ν).obj L).obj :=
    S.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le _ hL
  obtain ⟨n, φ, hφclosed, hφover, ⟨eφ⟩⟩ :=
    Stacks.AlgebraicGeometry.exists_isClosedImmersion_of_surjectsOnDegreeTwo
      (g.normalization ↘ Spec (.of K)) ((InvertibleSheaf.pullback ν).obj L).obj hsurj
  haveI : IsClosedImmersion φ := hφclosed
  -- The comparison of the base-change and polynomial models of projective space.
  let grad := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison K n
  let e := grad.iso
  have hirr : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))).map
        grad.coordinateMap := by
    apply (HomogeneousIdeal.irrelevant_le _).2
    intro d hd p hp
    have hsum : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
        grad.coordinateMap (MvPolynomial.monomial m (1 : ULift.{u} ℤ)) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [grad.coordinateMap_apply]
      simp [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    rw [hsum]
    refine Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ ?_
    refine Ideal.mem_map_of_mem grad.coordinateMap
      (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ?_)
    exact MvPolynomial.isHomogeneous_monomial (1 : ULift.{u} ℤ)
      (by rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hm))
  have htint : e.hom ≫ Proj.map grad.coordinateMap hirr =
      Stacks.AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K)) := by
    rw [← Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare.coordinateProjMap_eq_projMap
      grad.coordinateMap grad.domain_eq_top hirr]
    exact grad.toIntegral
  obtain ⟨eℤ⟩ := HodgeAtoms.projTwistOne_stacks_tauCeti
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
  have hcover : (⨆ i, Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (n + 1)) (ULift.{u} ℤ)).le
  have htwistK : (Scheme.Modules.pullback (Proj.map grad.coordinateMap hirr)).obj
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} n) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1 :=
    (Scheme.Modules.pullback (Proj.map grad.coordinateMap hirr)).mapIso eℤ ≪≫
      Proj.pullbackTwistingSheafIso grad.coordinateMap hirr
        (fun i => MvPolynomial.X i) (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
        hcover 1
  have htwist : (Scheme.Modules.pullback e.hom).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1) ≅
      Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of K)) := by
    refine ((Scheme.Modules.pullback e.hom).mapIso htwistK).symm ≪≫ ?_
    show _ ≅ (Scheme.Modules.pullback
      (Stacks.AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K)))).obj
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} n)
    rw [← htint]
    exact (Scheme.Modules.pullbackComp e.hom (Proj.map grad.coordinateMap hirr)).app _
  have hLiso : ((InvertibleSheaf.pullback ν).obj L).obj ≅
      (Scheme.Modules.pullback (φ ≫ e.hom)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1) :=
    eφ.symm ≪≫ ((Scheme.Modules.pullback φ).mapIso htwist).symm ≪≫
      (Scheme.Modules.pullbackComp φ e.hom).app _
  have hproj : Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n =
      AlgebraicGeometry.Proj.projToSpec (Fin (n + 1)) K := by
    simp only [Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff,
      AlgebraicGeometry.Proj.projToSpec,
      Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap]
  have hi : (φ ≫ e.hom) ≫ AlgebraicGeometry.Proj.projToSpec (Fin (n + 1)) K =
      g.normalization ↘ Spec (.of K) := by
    rw [← hproj, Category.assoc,
      Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff]
    exact hφover
  have hp : CategoryTheory.IsPullback (𝟙 g.normalization)
      (g.normalization ↘ Spec (.of K)) (g.normalization ↘ Spec (.of K))
      (𝟙 (Spec (.of K))) :=
    CategoryTheory.IsPullback.of_id_fst
  haveI : Nonempty g.normalization := ⟨genericPoint g.normalization⟩
  exact HodgeAtoms.closedImmersion_proj_baseChange_isVeryAmple (𝟙 (Spec (.of K))) n
    (φ ≫ e.hom) hi (𝟙 g.normalization) hp ((InvertibleSheaf.pullback ν).obj L)
    ⟨by simpa using hLiso⟩

end HodgeAtoms
