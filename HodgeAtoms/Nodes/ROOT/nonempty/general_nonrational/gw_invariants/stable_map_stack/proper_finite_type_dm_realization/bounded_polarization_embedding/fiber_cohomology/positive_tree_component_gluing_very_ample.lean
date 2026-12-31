module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.projective_curve_pullback_o1_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.normalization_component_degree_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.standard_projective_bertini_line.proj_twist_one_stacks_tauceti
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveDegreeBound
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.IdealTwistVanishing
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentCriterion
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentPositivity
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Unconditional
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinateSquare
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.IntegralFinite
import StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.TwistDescent
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- Very ample restrictions to the normalizations glue to a very ample line bundle on a
genus-zero prestable curve. -/
@[blueprint "positive_tree_component_gluing_very_ample"]
theorem genusZeroCurve_componentwiseVeryAmple_gluing
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hlocal : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      IsVeryAmple K g.normalization ((InvertibleSheaf.pullback ν).obj L)) :
    IsVeryAmple K X L := by
  classical
  -- Basic instances and dimensions on `X`.
  haveI : IsProper (X ↘ Spec (.of K)) := inferInstance
  have hdimX : topologicalKrullDim X ≤ 1 := by
    have h : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := inferInstance
    exact (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (X ↘ Spec (.of K))).mp h
  haveI : AlgebraicGeometry.IsReduced X :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced
      (inferInstance : PrestableFamily (X ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
  haveI : AlgebraicGeometry.IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    __ := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K)) }
  have hneX : Nonempty X := by
    obtain ⟨x, -⟩ := (X ↘ Spec (.of K)).surjective (Classical.arbitrary _)
    exact ⟨x⟩
  have hdimX1 : topologicalKrullDim X = 1 := by
    have hpure : TauCeti.IsPureDimensional 1 X :=
      ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field
        (X ↘ Spec (.of K))).mp
        (TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
          (X ↘ Spec (.of K)))).2
    obtain ⟨x⟩ := hneX
    have hv := irreducibleComponent_mem_irreducibleComponents x
    have h1 : topologicalKrullDim (irreducibleComponent x : Set X) = 1 :=
      TauCeti.isPureDimensional_iff.mp hpure _ hv
    have hle : topologicalKrullDim (irreducibleComponent x : Set X) ≤
        topologicalKrullDim X :=
      Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal
    exact le_antisymm hdimX (h1 ▸ hle)
  -- Step A: very ampleness on a normalization gives Euler degree at least one.
  have hdeg1 : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L) := by
    intro v hv
    dsimp only
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
    haveI : AlgebraicGeometry.IsIntegral g.normalization :=
      Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField
        hv.1.genericPoint
    haveI : IsFinite ν :=
      isFinite_fromNormalization_fromSpecResidueField K (X ↘ Spec (.of K))
        hv.1.genericPoint
    haveI hProp : IsProper (g.normalization ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (ν ≫ (X ↘ Spec (.of K))))
    obtain ⟨νCE, -, hcurveN, -, -, -⟩ :=
      component_generic_normalization_is_modification K (X ↘ Spec (.of K)) hv
    haveI : g.normalization.IsCurveOver K := hcurveN
    obtain ⟨r, s, j0, -, -, -⟩ := hlocal v hv
    have hRank : Module.finrank K Γ(((InvertibleSheaf.pullback ν).obj L).obj, ⊤) = r + 1 := by
      rw [Module.finrank_eq_card_basis s]; simp
    obtain ⟨j, hjclosed, hjover, α, -⟩ :=
      veryAmple_basisCompleteLinearSeries ((InvertibleSheaf.pullback ν).obj L) r hRank
        (hlocal v hv) s
    haveI : IsClosedImmersion j := hjclosed
    let O1 : InvertibleSheaf (Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)) :=
      ⟨Proj.twistingSheaf _ 1, by
        have hcoverU : (⨆ i : ULift (Fin (r + 1)),
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i.down)) = ⊤ := by
          rw [iSup_ulift]
          exact Proj.iSup_basicOpen_eq_top
            (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) MvPolynomial.X
            (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le
        exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun i : ULift (Fin (r + 1)) =>
            (MvPolynomial.X i.down : MvPolynomial (Fin (r + 1)) K))
          (fun i => MvPolynomial.X_mem_homogeneousSubmodule i.down)
          hcoverU 1⟩
    have hO1obj : O1.obj = Proj.twistingSheaf _ 1 := rfl
    have eJ : (InvertibleSheaf.pullback j).obj O1 ≅ (InvertibleSheaf.pullback ν).obj L := by
      have emod : ((InvertibleSheaf.pullback j).obj O1).obj ≅
          ((InvertibleSheaf.pullback ν).obj L).obj := by
        rw [InvertibleSheaf.pullback_obj_obj, hO1obj]
        exact α
      exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.preimageIso emod
    let pN : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ⟶ Spec (.of K) :=
      Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap K ((MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 0)))
    have hcomm : j ≫ pN = (g.normalization ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) := by
      rw [Category.comp_id]; exact hjover
    have hproj := projective_curve_pullback_o1_degree (𝟙 (Spec (.of K))) r
      g.normalization pN j hcomm O1 rfl
    have hrange : ¬ (Set.range
        (CategoryTheory.Limits.pullback.lift j (g.normalization ↘ Spec (.of K))
          hcomm)).Subsingleton := by
      intro hsub
      haveI : Nontrivial g.normalization :=
        TauCeti.nontrivial_of_topologicalKrullDim_pos (by
          simp [Scheme.IsCurveOver.topologicalKrullDim_eq_one K])
      obtain ⟨x, y, hxy⟩ := exists_pair_ne g.normalization
      apply hxy
      apply hjclosed.isClosedEmbedding.isEmbedding.injective
      have e1 : ∀ z : g.normalization, j z =
          CategoryTheory.Limits.pullback.fst pN (𝟙 (Spec (.of K)))
            (CategoryTheory.Limits.pullback.lift j (g.normalization ↘ Spec (.of K))
              hcomm z) := by
        intro z
        have h := congrFun (congrArg
          (fun k : g.normalization ⟶
              Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) => ⇑k)
          (CategoryTheory.Limits.pullback.lift_fst j (g.normalization ↘ Spec (.of K))
            hcomm)) z
        simpa only [Scheme.Hom.comp_apply] using h.symm
      have hlift : CategoryTheory.Limits.pullback.lift j (g.normalization ↘ Spec (.of K))
            hcomm x =
          CategoryTheory.Limits.pullback.lift j (g.normalization ↘ Spec (.of K))
            hcomm y :=
        hsub (Set.mem_range_self x) (Set.mem_range_self y)
      rw [e1 x, e1 y, hlift]
    have h1 := hproj.2 hrange
    rw [← InvertibleSheaf.eulerDegree_congr K
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso eJ)]
    exact h1
  -- Invertibility instances for `L.obj` in the Stacks spelling.
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 := by
    obtain ⟨q, hq⟩ := L.property.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    haveI : Nonempty (q.generators i).I := hq.basisNonempty i
    haveI : Unique (q.generators i).I :=
      { default := Classical.arbitrary _, uniq := fun j => Subsingleton.elim j _ }
    exact ⟨Equiv.ofUnique _ _⟩
  haveI : Stacks.Ample.IsInvertibleModule X L.obj :=
    (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one
      X L.obj).mpr inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property L.obj :=
    Stacks.AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  -- `L` is ample on `X`: its degree on every reduced component is positive.
  have hample : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X L.obj := by
    rw [Stacks.AlgebraicGeometry.isAmple_iff_forall_invertibleCurveDegree_reducedComponent_pos
      K (X ↘ Spec (.of K)) hdimX L.obj]
    intro ξ
    have hξ := (Stacks.AlgebraicGeometry.ComponentDegrees.mem_genericPointsOne_iff).mp
      ξ.property
    set v : Set X := closure {ξ.val} with hvdef
    have hv : v ∈ irreducibleComponents X := hξ.1
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
    haveI : AlgebraicGeometry.IsIntegral g.normalization :=
      Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField
        hv.1.genericPoint
    obtain ⟨νCE0, -, hcurveN0, -, -, -⟩ :=
      component_generic_normalization_is_modification K (X ↘ Spec (.of K)) hv
    haveI : g.normalization.IsCurveOver K := hcurveN0
    let CE' := (Scheme.IdealSheafData.vanishingIdeal
      ⟨v, isClosed_of_mem_irreducibleComponents v hv⟩).subscheme
    let ιE' : CE' ⟶ X := (Scheme.IdealSheafData.vanishingIdeal
      ⟨v, isClosed_of_mem_irreducibleComponents v hv⟩).subschemeι
    haveI : AlgebraicGeometry.IsIntegral CE' :=
      Stacks.AlgebraicGeometry.ComponentDegrees.isIntegral_reducedComponent X ξ
    haveI hPropCE' : IsProper (CE' ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (ιE' ≫ (X ↘ Spec (.of K))))
    have hdimCE' : topologicalKrullDim CE' = 1 := by
      have hRange : Set.range ιE' = v := by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      have hEquiv : CE' ≃ₜ (v : Set X) :=
        ιE'.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
      rw [hEquiv.isHomeomorph.topologicalKrullDim_eq]
      exact hξ.2
    -- Euler degree is unchanged between the normalization and the reduced component:
    -- this is the component-degree equality for the identity prestable map.
    let P : PointedPrestableFamily (Spec (.of K)) 0 :=
      { total := X
        toBase := X ↘ Spec (.of K)
        marking := fun i => Fin.elim0 i
        marking_comp_toBase := fun i => Fin.elim0 i
        pairwise_disjoint_range := fun i => Fin.elim0 i
        range_marking_subset_smoothLocus := fun i => Fin.elim0 i }
    have hcomp := normalization_eulerDegree_eq_componentDegree P (𝟙 X)
      (Category.id_comp _) L v hv
    dsimp only at hcomp
    rw [Category.comp_id] at hcomp
    have hmod : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L) =
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ιE').obj L) := by
      rw [hcomp]
      simp only [PrestableMap.componentDegree_def,
        LineBundleClass.intersectionNumber_def,
        LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      rw [Category.comp_id]
      rfl
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        ((InvertibleSheaf.pullback ιE').obj L).obj 1 := by
      obtain ⟨q, hq⟩ := ((InvertibleSheaf.pullback ιE').obj L).property.exists_isInvertible
      refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
      haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
      haveI : Nonempty (q.generators i).I := hq.basisNonempty i
      haveI : Unique (q.generators i).I :=
        { default := Classical.arbitrary _, uniq := fun j => Subsingleton.elim j _ }
      exact ⟨Equiv.ofUnique _ _⟩
    haveI : Stacks.Ample.IsInvertibleModule CE' ((InvertibleSheaf.pullback ιE').obj L).obj :=
      (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one
        CE' ((InvertibleSheaf.pullback ιE').obj L).obj).mpr inferInstance
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible CE'.presheaf
        CE'.ringCatSheaf.property ((InvertibleSheaf.pullback ιE').obj L).obj :=
      Stacks.AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule
        ((InvertibleSheaf.pullback ιE').obj L).obj
    have hconv : Stacks.AlgebraicGeometry.invertibleCurveDegree K
          (CE' ↘ Spec (.of K)) hdimCE'.le
          ((InvertibleSheaf.pullback ιE').obj L).obj =
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ιE').obj L) := by
      rw [HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub
        hdimCE'.le]
      have htriv : Scheme.Modules.eulerCharBelow K CE'
            (InvertibleSheaf.trivial CE').obj 2 =
          Scheme.Modules.eulerCharBelow K CE'
            (SheafOfModules.unit CE'.ringCatSheaf) 2 := by
        rw [InvertibleSheaf.trivial_obj]
        exact Scheme.Modules.eulerCharBelow_congr K
          (TauCeti.SheafOfModules.freePUnitIsoUnit CE'.ringCatSheaf) 2
      rw [← htriv, Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
        ← InvertibleSheaf.eulerDegree_eq_finrank_sub]
    have h1v := hdeg1 v hv
    have hgoal : (0 : ℤ) < Stacks.AlgebraicGeometry.invertibleCurveDegree K
        (CE' ↘ Spec (.of K)) hdimCE'.le
        ((InvertibleSheaf.pullback ιE').obj L).obj := by
      rw [hconv, ← hmod]
      exact lt_of_lt_of_le one_pos h1v
    exact hgoal
  -- The Cohen–Macaulay curve situation for `X` over `K`.
  haveI : CategoryTheory.IsIso
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop) := by
    haveI : GeometricallyReduced (X ↘ Spec (.of K)) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne
        (f := X ↘ Spec (.of K))).geometricallyReduced
    rw [ConcreteCategory.isIso_iff_bijective]
    have h := X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected K
    have hfun : (⇑(ConcreteCategory.hom
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop)) : K → Γ(X, ⊤)) =
        ⇑(Scheme.Modules.baseRingToGlobalSections K X) := by
      funext c
      simp [Scheme.Modules.baseRingToGlobalSections_apply]
    rw [hfun]; exact h
  -- Degree-two surjectivity via the subcurve degree bound.
  have hsurj : Stacks.AlgebraicGeometry.SurjectsOnDegreeTwo (X ↘ Spec (.of K)) L.obj := by
    refine Stacks.AlgebraicGeometry.CohenMacaulayCurveSituation.surjectsOnDegreeTwo_of_forall_isZero_cohomology_idealTwist
      (S := { k := K, X := X, f := X ↘ Spec (.of K), dimension_one := hdimX1 }) L.obj ?_
    intro Z hZdim hZne hZdeg
    by_contra hne
    obtain ⟨Y, hYred, hYconn, hYdim, hYle⟩ :=
      Stacks.AlgebraicGeometry.exists_subcurve_invertibleCurveDegree_le_of_not_isZero_cohomology_idealTwist
        (X ↘ Spec (.of K)) hdimX1 L.obj Z hZdim hne
    have hχ : (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank K
        (Stacks.AlgebraicGeometry.cohomologyOverField K (Y.subschemeι ≫ (X ↘ Spec (.of K)))
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) n) : ℤ)) = 1 := by
      haveI : IsReduced Y.subscheme := hYred
      haveI : ConnectedSpace Y.subscheme := hYconn
      haveI : IsProper (Y.subschemeι ≫ (X ↘ Spec (.of K))) := inferInstance
      have h1coh : Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1) := by
        have hS := Y.shortExact_toPushforwardSubscheme
        have hX2 : Subsingleton (Scheme.Modules.Cohomology
            (Scheme.Modules.unit X) 1) :=
          genusZeroCurve_structure_sheaf_h1_vanishing hgenus
        have hX1 : Subsingleton (Scheme.Modules.Cohomology Y.sheaf 2) := by
          have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le
            K (X ↘ Spec (.of K)) hdimX Y.sheaf 2 le_rfl
          have hz' := (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup
            K (X ↘ Spec (.of K)) Y.sheaf 2).mp hz
          exact (Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
            X.ringCatSheaf 2 Y.sheaf).mp hz'
        have hX3 : Subsingleton (Scheme.Modules.Cohomology Y.pushforwardSubscheme 1) :=
          Scheme.Modules.subsingleton_cohomology_X₃ hS 1 2 rfl hX2 hX1
        have eiso := Y.subschemeι.cohomologyPushforwardIsoOfIsAffineHom
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1
        have heq : (Scheme.Modules.Cohomology Y.pushforwardSubscheme 1) ≃
            (Scheme.Modules.Cohomology
              (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1) :=
          Equiv.ofBijective eiso.hom
            ((ConcreteCategory.isIso_iff_bijective eiso.hom).mp eiso.isIso_hom)
        exact heq.subsingleton_congr.mp hX3
      have h0 : Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K
          (Y.subschemeι ≫ (X ↘ Spec (.of K)))
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) 0) = 1 := by
        haveI : IsProper (Y.subscheme ↘ Spec (.of K)) :=
          inferInstanceAs (IsProper (Y.subschemeι ≫ (X ↘ Spec (.of K))))
        have hbij := Y.subscheme.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace K
        letI : Algebra K Γ(Y.subscheme, ⊤) :=
          (Scheme.Modules.baseRingToGlobalSections K Y.subscheme).toAlgebra
        have hfinΓ : Module.finrank K Γ(Y.subscheme, ⊤) = 1 := by
          have hbij' : Function.Bijective (algebraMap K Γ(Y.subscheme, ⊤)) := by
            simpa only [RingHom.algebraMap_toAlgebra] using hbij
          have e := AlgEquiv.ofBijective (Algebra.ofId K Γ(Y.subscheme, ⊤)) hbij'
          rw [← e.toLinearEquiv.finrank_eq]
          exact Module.finrank_self K
        have e0 := Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearIso K
          (Y.subschemeι ≫ (X ↘ Spec (.of K)))
          (SheafOfModules.unit Y.subscheme.ringCatSheaf)
        have e0lin : (Stacks.AlgebraicGeometry.cohomologyOverField K
              (Y.subschemeι ≫ (X ↘ Spec (.of K)))
              (SheafOfModules.unit Y.subscheme.ringCatSheaf) 0) ≃ₗ[K]
            (Stacks.AlgebraicGeometry.restrictScalarsOverBase K
              (Y.subschemeι ≫ (X ↘ Spec (.of K)))).obj
              ((SheafOfModules.evaluation Y.subscheme.ringCatSheaf
                (Opposite.op ⊤)).obj
                (SheafOfModules.unit Y.subscheme.ringCatSheaf)) :=
          e0.toLinearEquiv
        rw [e0lin.finrank_eq]
        have eΓ : (Stacks.AlgebraicGeometry.restrictScalarsOverBase K
              (Y.subschemeι ≫ (X ↘ Spec (.of K)))).obj
              ((SheafOfModules.evaluation Y.subscheme.ringCatSheaf
                (Opposite.op ⊤)).obj
                (SheafOfModules.unit Y.subscheme.ringCatSheaf)) ≃ₗ[K]
            Γ(Y.subscheme, ⊤) :=
          { toEquiv := Equiv.refl _
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              simp only [Equiv.coe_refl, RingHom.id_apply, Algebra.smul_def,
                RingHom.algebraMap_toAlgebra,
                Scheme.Modules.baseRingToGlobalSections_apply]
              show ((Scheme.ΓSpecIso (.of K)).inv ≫
                  (Y.subschemeι ≫ (X ↘ Spec (.of K))).appLE ⊤ ⊤ le_rfl).hom r • x = _
              have hscalar : ((Scheme.ΓSpecIso (.of K)).inv ≫
                    (Y.subschemeι ≫ (X ↘ Spec (.of K))).appLE ⊤ ⊤ le_rfl).hom r =
                  (Y.subscheme ↘ Spec (.of K)).appTop
                    ((Scheme.ΓSpecIso (.of K)).inv r) := by
                simp [Scheme.Hom.appLE]
                rw [show (Y.subscheme ↘ Spec (.of K)) =
                    Y.subschemeι ≫ (X ↘ Spec (.of K)) from rfl,
                  Scheme.Hom.appTop, Scheme.Hom.comp_app]; rfl
              rw [hscalar]
              rfl }
        rw [eΓ.finrank_eq]
        exact hfinΓ
      have h1 : Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K
          (Y.subschemeι ≫ (X ↘ Spec (.of K)))
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1) = 0 := by
        have hz : CategoryTheory.Limits.IsZero
            (Stacks.AlgebraicGeometry.cohomologyOverField K
              (Y.subschemeι ≫ (X ↘ Spec (.of K)))
              (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1) :=
          (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup
            K (Y.subschemeι ≫ (X ↘ Spec (.of K)))
            (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1).mpr
            ((Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
              Y.subscheme.ringCatSheaf 1 _).mpr h1coh)
        haveI : Subsingleton (Stacks.AlgebraicGeometry.cohomologyOverField K
            (Y.subschemeι ≫ (X ↘ Spec (.of K)))
            (SheafOfModules.unit Y.subscheme.ringCatSheaf) 1) :=
          ModuleCat.isZero_iff_subsingleton.mp hz
        exact Module.finrank_zero_of_subsingleton
      have hge2 : ∀ n : ℕ, 2 ≤ n → Module.finrank K
          (Stacks.AlgebraicGeometry.cohomologyOverField K
            (Y.subschemeι ≫ (X ↘ Spec (.of K)))
            (SheafOfModules.unit Y.subscheme.ringCatSheaf) n) = 0 := by
        intro n hn
        have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le
          K (Y.subschemeι ≫ (X ↘ Spec (.of K))) hYdim.le
          (SheafOfModules.unit Y.subscheme.ringCatSheaf) n hn
        haveI : Subsingleton (Stacks.AlgebraicGeometry.cohomologyOverField K
            (Y.subschemeι ≫ (X ↘ Spec (.of K)))
            (SheafOfModules.unit Y.subscheme.ringCatSheaf) n) :=
          ModuleCat.isZero_iff_subsingleton.mp hz
        exact Module.finrank_zero_of_subsingleton
      have hsupp : Function.support (fun n : ℕ => (-1 : ℤ) ^ n *
          (Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K
            (Y.subschemeι ≫ (X ↘ Spec (.of K)))
            (SheafOfModules.unit Y.subscheme.ringCatSheaf) n) : ℤ)) ⊆
          ↑({0, 1} : Finset ℕ) := by
        intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        by_contra hcon
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
        apply hn
        have h2 : 2 ≤ n := by omega
        rw [hge2 n h2]
        simp
      rw [finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide)]
      simp [h0, h1]
    letI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Y.subscheme.presheaf
        Y.subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback Y.subschemeι).obj L.obj) :=
      Stacks.AlgebraicGeometry.Tag09NY.isInvertible_modulePullback Y.subschemeι L.obj inferInstance
    letI : Algebra K Γ((Z ⊔ Y).subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        (((Z ⊔ Y).subschemeι ≫ (X ↘ Spec (.of K))).appTop)).hom.toAlgebra
    have hdegY : 1 ≤ Stacks.AlgebraicGeometry.invertibleCurveDegree K
        (Y.subschemeι ≫ (X ↘ Spec (.of K))) hYdim.le
        ((Scheme.Modules.pullback Y.subschemeι).obj L.obj) := by
      haveI : IsReduced Y.subscheme := hYred
      haveI : IsProper (Y.subschemeι ≫ (X ↘ Spec (.of K))) := inferInstance
      rw [Stacks.AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree_one,
        Stacks.AlgebraicGeometry.ComponentDegrees.curveDegree_eq_finsum_componentDegree_of_isProper]
      have hterm : ∀ ξ : Stacks.AlgebraicGeometry.ComponentDegrees.genericPointsOne
            Y.subscheme,
          (1 : ℤ) ≤ (Stacks.AlgebraicGeometry.ComponentDegrees.componentMultiplicity
              Y.subscheme ξ : ℤ) *
            Stacks.AlgebraicGeometry.ComponentDegrees.componentDegree
              K (Y.subschemeι ≫ (X ↘ Spec (.of K))) hYdim.le
              ((Scheme.Modules.pullback Y.subschemeι).obj L.obj) 1 ξ := by
        intro ξ
        rw [Stacks.AlgebraicGeometry.ComponentDegrees.componentMultiplicity_eq_one_of_isReduced ξ]
        simp only [Nat.cast_one, one_mul]
        haveI : Stacks.AlgebraicGeometry.IsCurve K
            ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι Y.subscheme ξ ≫
              Y.subschemeι) ≫ (X ↘ Spec (.of K))) := by
          rw [Category.assoc]
          exact Stacks.AlgebraicGeometry.ComponentDegrees.isCurve_reducedComponentι_comp
            K (Y.subschemeι ≫ (X ↘ Spec (.of K))) ξ
        have hpos := Stacks.AlgebraicGeometry.invertibleCurveDegree_pullback_pos_of_isAmple
          K (X ↘ Spec (.of K))
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι Y.subscheme ξ ≫
            Y.subschemeι)
          (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
            Y.subscheme hYdim.le ξ) L.obj hample
        have hcompEq : Stacks.AlgebraicGeometry.ComponentDegrees.componentDegree
              K (Y.subschemeι ≫ (X ↘ Spec (.of K))) hYdim.le
              ((Scheme.Modules.pullback Y.subschemeι).obj L.obj) 1 ξ =
            Stacks.AlgebraicGeometry.invertibleCurveDegree K
              ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι Y.subscheme ξ ≫
                Y.subschemeι) ≫ (X ↘ Spec (.of K)))
              (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
                Y.subscheme hYdim.le ξ)
              ((Scheme.Modules.pullback
                (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι Y.subscheme ξ ≫
                  Y.subschemeι)).obj L.obj) := by
          unfold Stacks.AlgebraicGeometry.ComponentDegrees.componentDegree
          rw [← Stacks.AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree_one]
          exact Stacks.AlgebraicGeometry.invertibleCurveDegree_congr K
            (Category.assoc _ _ _).symm _
            ((Scheme.Modules.pullbackComp _ _).app L.obj)
        omega
      haveI : AlgebraicGeometry.IsNoetherian Y.subscheme := {
        __ := LocallyOfFiniteType.isLocallyNoetherian
          (Y.subschemeι ≫ (X ↘ Spec (.of K)))
        __ := QuasiCompact.compactSpace_of_compactSpace
          (Y.subschemeι ≫ (X ↘ Spec (.of K))) }
      haveI : Fintype (Stacks.AlgebraicGeometry.ComponentDegrees.genericPointsOne
          Y.subscheme) :=
        (Stacks.AlgebraicGeometry.ComponentDegrees.finite_genericPointsOne
          Y.subscheme).fintype
      obtain ⟨ξ₀⟩ : Nonempty (Stacks.AlgebraicGeometry.ComponentDegrees.genericPointsOne
          Y.subscheme) := by
        have hex : ∃ C : irreducibleComponents Y.subscheme,
            topologicalKrullDim C.val = 1 := by
          by_contra hcon
          push_neg at hcon
          have hkey : ∀ d : WithBot ℕ∞, d ≤ 1 → d ≠ 1 → d ≤ 0 := by
            intro d
            induction d using WithBot.recBotCoe with
            | bot => intro _ _; exact bot_le
            | coe n =>
              intro h1 hne1
              have hn1 : n ≤ 1 := by exact_mod_cast h1
              have hn0 : n = 0 := by
                by_contra hne
                apply hne1
                have hge1 : (1 : ℕ∞) ≤ n := by
                  induction n using ENat.recTopCoe with
                  | top => exact le_top
                  | coe m =>
                    have hm : 0 < m := by
                      by_contra hm0
                      push_neg at hm0
                      apply hne
                      rw [Nat.eq_zero_of_le_zero hm0]
                      simp
                    exact_mod_cast hm
                have hneq : n = 1 := le_antisymm hn1 hge1
                rw [hneq]
                rfl
              rw [hn0]
              exact le_rfl
          have hle0 : ∀ C : irreducibleComponents Y.subscheme,
              topologicalKrullDim C.val ≤ 0 := by
            intro C
            have h1le : topologicalKrullDim C.val ≤ 1 :=
              (Topology.IsInducing.topologicalKrullDim_le
                Topology.IsInducing.subtypeVal).trans_eq hYdim
            exact hkey _ h1le (hcon C)
          have hle : topologicalKrullDim Y.subscheme ≤ 0 := by
            rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
            exact iSup_le hle0
          rw [hYdim] at hle
          exact (by decide : ¬ ((1 : WithBot ℕ∞) ≤ 0)) hle
        obtain ⟨C, hCdim⟩ := hex
        have hgen : IsGenericPoint C.property.1.genericPoint C.val :=
          C.property.1.isGenericPoint_genericPoint
            (isClosed_of_mem_irreducibleComponents _ C.property)
        refine ⟨⟨C.property.1.genericPoint, ?_⟩⟩
        rw [Stacks.AlgebraicGeometry.ComponentDegrees.mem_genericPointsOne_iff]
        constructor
        · show closure {C.property.1.genericPoint} ∈ irreducibleComponents Y.subscheme
          rw [hgen.def]
          exact C.property
        · rw [hgen.def]
          exact hCdim
      rw [finsum_eq_sum_of_fintype]
      exact le_trans (hterm ξ₀)
        (Finset.single_le_sum (fun ξ _ => le_trans zero_le_one (hterm ξ))
          (Finset.mem_univ ξ₀))
    have hZY : (Module.finrank K Γ((Z ⊔ Y).subscheme, ⊤) : ℤ) ≤ 2 := by
      letI : Algebra K Γ(Z.subscheme, ⊤) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫
          ((Z.subschemeι ≫ (X ↘ Spec (.of K))).appTop)).hom.toAlgebra
      have hZdeg' : Module.finrank K Γ(Z.subscheme, ⊤) = 2 := hZdeg
      haveI : IsFinite (Z.subschemeι ≫ (X ↘ Spec (.of K))) :=
        Stacks.AlgebraicGeometry.isFinite_of_isProper_of_topologicalKrullDim_le_zero
          (Z.subschemeι ≫ (X ↘ Spec (.of K))) hZdim
      haveI : IsAffine Z.subscheme :=
        Stacks.AlgebraicGeometry.Space.isAffine_of_isFinite
          (Z.subschemeι ≫ (X ↘ Spec (.of K))) inferInstance inferInstance
      let Wι : (Z ⊔ Y).subscheme ⟶ Z.subscheme :=
        Scheme.IdealSheafData.subschemeMap (Z ⊔ Y) Z (𝟙 X)
          (by simpa using le_sup_left)
      have hWι : Wι ≫ Z.subschemeι = (Z ⊔ Y).subschemeι := by
        rw [Scheme.IdealSheafData.subschemeMap_subschemeι, Category.comp_id]
      haveI : IsClosedImmersion (Wι ≫ Z.subschemeι) :=
        hWι.symm ▸ inferInstance
      haveI : IsClosedImmersion Wι :=
        IsClosedImmersion.of_comp_isClosedImmersion Wι Z.subschemeι
      have hsurjΓ : Function.Surjective (Wι.app ⊤) :=
        Scheme.Hom.app_surjective Wι ⊤ (isAffineOpen_top Z.subscheme)
      let φ : Γ(Z.subscheme, ⊤) →ₐ[K] Γ((Z ⊔ Y).subscheme, ⊤) :=
        { toRingHom := (Wι.app ⊤).hom
          commutes' := fun c => by
            simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.comp_appTop,
              ConcreteCategory.comp_apply, ← Category.assoc, ← hWι]
            rfl }
      haveI : Module.Finite K Γ(Z.subscheme, ⊤) :=
        Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper
          K (Z.subschemeι ≫ (X ↘ Spec (.of K)))
      have hle := LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap)
        (fun w => by
          obtain ⟨z, hz⟩ := hsurjΓ w
          exact ⟨z, hz⟩)
      have h2 : Module.finrank K Γ((Z ⊔ Y).subscheme, ⊤) ≤ 2 := hZdeg' ▸ hle
      exact_mod_cast h2
    rw [hχ] at hYle
    have hle : Stacks.AlgebraicGeometry.invertibleCurveDegree K
        (Y.subschemeι ≫ (X ↘ Spec (.of K))) hYdim.le
        ((Scheme.Modules.pullback Y.subschemeι).obj L.obj) ≤
        -2 * (1 : ℤ) + (Module.finrank K Γ((Z ⊔ Y).subscheme, ⊤) : ℤ) := hYle
    omega
  -- The closed immersion from degree-two surjectivity, transported to the polynomial
  -- projective model, gives very ampleness in the project's sense.
  obtain ⟨n, φ, hφclosed, hφover, ⟨eφ⟩⟩ :=
    Stacks.AlgebraicGeometry.exists_isClosedImmersion_of_surjectsOnDegreeTwo
      (X ↘ Spec (.of K)) L.obj hsurj
  haveI : IsClosedImmersion φ := hφclosed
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
  have hLiso : L.obj ≅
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
      X ↘ Spec (.of K) := by
    rw [← hproj, Category.assoc,
      Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff]
    exact hφover
  have hp : CategoryTheory.IsPullback (𝟙 X)
      (X ↘ Spec (.of K)) (X ↘ Spec (.of K))
      (𝟙 (Spec (.of K))) :=
    CategoryTheory.IsPullback.of_id_fst
  haveI : Nonempty X := hneX
  exact HodgeAtoms.closedImmersion_proj_baseChange_isVeryAmple (𝟙 (Spec (.of K))) n
    (φ ≫ e.hom) hi (𝟙 X) hp L ⟨hLiso⟩

end HodgeAtoms
