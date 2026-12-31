module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_diagrams
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_structure_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a compatible comparison of representable tests on slices, the pulled-back ring
section on the test is the value of the absolute comparison. -/
theorem pulledRing_of_chartSliceComparison
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type 1)] [HasWeakSheafify K (Type 1)]
    {E' : Type 1} [Category.{1} E'] (p' : E' ⥤ C) (q' : E' ⥤ D)
    {R' : Sheaf J CommRingCat.{1}} {T' : Sheaf K CommRingCat.{1}}
    {v' : Sheaf.RingedToposMorphism R' T'}
    (d' : v'.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ≅
      sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q'.op)
    (W₀ A₀ : E')
    [HasWeakSheafify (J.over (p'.obj W₀)) (Type 1)]
    [HasWeakSheafify (K.over (q'.obj W₀)) (Type 1)]
    [HasWeakSheafify (J.over (p'.obj W₀)) AddCommGrpCat.{1}]
    [HasWeakSheafify (K.over (q'.obj W₀)) AddCommGrpCat.{1}]
    [(J.over (p'.obj W₀)).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(K.over (q'.obj W₀)).WEqualsLocallyBijective AddCommGrpCat.{1}]
    (dat' : ChartSliceData R' T' v' (p'.obj W₀) (q'.obj W₀)
      (geometricChartComparison p' q' v'.geometric d' W₀))
    (fB : p'.obj A₀ ⟶ p'.obj W₀) (fV : q'.obj A₀ ⟶ q'.obj W₀)
    (rel : dat'.vA.geometric.L.obj
        ((presheafToSheaf (J.over (p'.obj W₀)) (Type 1)).obj (yoneda.obj (Over.mk fB))) ≅
      (presheafToSheaf (K.over (q'.obj W₀)) (Type 1)).obj (yoneda.obj (Over.mk fV)))
    (hrel : isChartSliceRepresentableComparison (p'.obj W₀) (q'.obj W₀) (Over.mk fB) (Over.mk fV)
      R' T' v' dat'.rEt dat'.rFl dat'.vA dat'.square dat'.eEt dat'.eFl
      (chartAbsoluteRepresentableMap p' q' v'.geometric d' A₀) rel)
    (x : R'.obj.obj (op (p'.obj A₀))) :
    cotangentPulledBackRingSections dat'.vA.geometric dat'.vA.structureMap
      (rel.inv.hom.app (op (Over.mk fV))
        ((toSheafify (K.over (q'.obj W₀)) (yoneda.obj (Over.mk fV))).app (op (Over.mk fV)) (𝟙 _))) x =
    (d'.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T')).app (op A₀)
      ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v'.geometric).homEquiv
        R' T' v'.structureMap).hom.app (op (p'.obj A₀))).hom x) := by
  let B₀ : Over (p'.obj W₀) := Over.mk fB
  let V₀ : Over (q'.obj W₀) := Over.mk fV
  let pt := rel.inv.hom.app (op V₀) ((toSheafify (K.over (q'.obj W₀)) (yoneda.obj V₀)).app (op V₀) (𝟙 V₀))
  have : IsIso (geometricChartComparison p' q' v'.geometric d' A₀) :=
    geometricChartComparison_isIso p' q' v'.geometric d' A₀
  let c := inv (geometricChartComparison p' q' v'.geometric d' A₀)
  have hc : geometricChartComparison p' q' v'.geometric d' A₀ ≫ c = 𝟙 _ := IsIso.hom_inv_id _
  have hρ : rel.hom ≫ chartSliceYonedaProjection K V₀ =
      dat'.vA.geometric.L.map (chartSliceYonedaProjection J B₀ ≫
        dat'.eEt.inv.app ((presheafToSheaf J (Type 1)).obj (yoneda.obj (p'.obj A₀)))) ≫
      dat'.square.toGeometricIso.alpha.hom.app
        ((presheafToSheaf J (Type 1)).obj (yoneda.obj (p'.obj A₀))) ≫
      dat'.rFl.geometric.L.map (geometricChartComparison p' q' v'.geometric d' A₀) ≫
      dat'.eFl.hom.app ((presheafToSheaf K (Type 1)).obj (yoneda.obj (q'.obj A₀))) := by
    have ha : chartAbsoluteRepresentableMap p' q' v'.geometric d' A₀ =
        geometricChartComparison p' q' v'.geometric d' A₀ :=
      (chartAbsoluteRepresentableMap_eq p' q' v'.geometric d' A₀).trans
        (geometricChartComparison_def p' q' v'.geometric d' A₀).symm
    rw [ha] at hrel
    exact ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hrel).w
  let κv : v'.geometric.L.obj ((sheafCompose J (forget CommRingCat.{1})).obj R') ⟶
      (sheafCompose K (forget CommRingCat.{1})).obj T' :=
    (sheafCompose K (forget CommRingCat.{1})).map v'.structureMap
  let κS : dat'.vA.geometric.L.obj
        ((sheafCompose (J.over (p'.obj W₀)) (forget CommRingCat.{1})).obj (R'.over (p'.obj W₀))) ⟶
      (sheafCompose (K.over (q'.obj W₀)) (forget CommRingCat.{1})).obj (T'.over (q'.obj W₀)) :=
    (sheafCompose (K.over (q'.obj W₀)) (forget CommRingCat.{1})).map dat'.vA.structureMap
  obtain ⟨s0, rfl⟩ := (bijective_eval_sheafify_yoneda (p'.obj A₀)
    ((sheafCompose J (forget CommRingCat.{1})).obj R')).2 x
  let x₀ := s0.hom.app (op (p'.obj A₀))
    (((sheafificationAdjunction J (Type 1)).unit.app (yoneda.obj (p'.obj A₀))).app (op (p'.obj A₀)) (𝟙 _))
  have hR : (d'.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T')).app (op A₀)
      ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        v'.geometric).homEquiv R' T' v'.structureMap).hom.app (op (p'.obj A₀))).hom x₀) =
      (c ≫ v'.geometric.L.map s0 ≫ κv).hom.app (op (q'.obj A₀))
        (((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj (q'.obj A₀))).app (op (q'.obj A₀)) (𝟙 _)) := by
    have h1 := comparison_apply_eval p' q' v'.geometric d' A₀ c hc
      ((sheafCompose K (forget CommRingCat.{1})).obj T')
      (s0 ≫ v'.geometric.adj.homEquiv _ _ κv)
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      ← forget_ringedInverseDirect_homEquiv] at h1
    exact h1
  let hB : (presheafToSheaf (J.over (p'.obj W₀)) (Type 1)).obj (yoneda.obj B₀) ⟶
      (sheafCompose (J.over (p'.obj W₀)) (forget CommRingCat.{1})).obj (R'.over (p'.obj W₀)) :=
    ((sheafificationAdjunction (J.over (p'.obj W₀)) (Type 1)).homEquiv (yoneda.obj B₀) _).symm
      (yonedaEquiv.symm x₀)
  have hhB : hB = chartSliceYonedaProjection J B₀ ≫
      ((J.overPullback (Type 1) (p'.obj W₀)).map s0) := by
    apply (bijective_eval_sheafify_yoneda B₀ _).1
    have hL : hB.hom.app (op B₀)
        (((sheafificationAdjunction (J.over (p'.obj W₀)) (Type 1)).unit.app (yoneda.obj B₀)).app (op B₀) (𝟙 B₀)) =
        x₀ := by
      have h3 := (sheafificationAdjunction (J.over (p'.obj W₀)) (Type 1)).homEquiv_unit (f := hB)
      rw [Equiv.apply_symm_apply] at h3
      exact (congrArg yonedaEquiv h3).symm.trans (yonedaEquiv.apply_symm_apply x₀)
    refine hL.trans ?_
    exact (congrArg (s0.hom.app (op (p'.obj A₀))) (chartSliceYonedaProjection_eval J B₀)).symm
  have hstep1 : cotangentPulledBackRingSections dat'.vA.geometric dat'.vA.structureMap pt x₀ =
      (rel.inv ≫ dat'.vA.geometric.L.map hB ≫ κS).hom.app (op V₀)
        (((sheafificationAdjunction (K.over (q'.obj W₀)) (Type 1)).unit.app (yoneda.obj V₀)).app (op V₀) (𝟙 V₀)) := by
    rw [← evaluateDirectImageSection_ring dat'.vA.geometric dat'.vA.structureMap pt x₀]
    have hf : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          dat'.vA.geometric).homEquiv (R'.over (p'.obj W₀)) (T'.over (q'.obj W₀))
            dat'.vA.structureMap).hom.app (op B₀)).hom x₀ =
        (dat'.vA.geometric.adj.homEquiv _ _ κS).hom.app (op B₀) x₀ :=
      congrArg (fun z => z.hom.app (op B₀) x₀)
        (forget_ringedInverseDirect_homEquiv dat'.vA.geometric dat'.vA.structureMap)
    refine (congrArg (evaluateDirectImageSection dat'.vA.geometric pt) hf).trans ?_
    exact evaluateDirectImageSection_transpose dat'.vA.geometric κS pt x₀
  have hstep2 : rel.inv ≫ dat'.vA.geometric.L.map hB ≫ κS =
      chartSliceYonedaProjection K V₀ ≫
        (K.overPullback (Type 1) (q'.obj W₀)).map (c ≫ v'.geometric.L.map s0 ≫ κv) := by
    rw [hhB]
    exact slice_comparison_structure dat'.eEt dat'.eFl dat'.square.toGeometricIso.alpha
      (geometricChartComparison p' q' v'.geometric d' A₀) c hc
      (chartSliceYonedaProjection J B₀) (chartSliceYonedaProjection K V₀) rel hρ
      s0 κv κS dat'.structureMap_square
  refine hstep1.trans ?_
  refine (congrArg (fun z => z.hom.app (op V₀)
    (((sheafificationAdjunction (K.over (q'.obj W₀)) (Type 1)).unit.app (yoneda.obj V₀)).app (op V₀) (𝟙 V₀)))
    hstep2).trans ?_
  exact (congrArg ((c ≫ v'.geometric.L.map s0 ≫ κv).hom.app (op (q'.obj A₀)))
    (chartSliceYonedaProjection_eval K V₀)).trans hR.symm

end HodgeAtoms.Stack
