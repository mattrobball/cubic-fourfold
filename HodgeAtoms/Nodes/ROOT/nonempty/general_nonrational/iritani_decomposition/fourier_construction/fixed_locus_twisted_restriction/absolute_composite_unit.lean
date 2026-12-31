module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_path_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pasted_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_paste_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_finish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_target_eq

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)


attribute [local irreducible] unboundedTotalDirectImage ringedToposCotangentComplex ringedToposTotalLeftPullback
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify

set_option cleanup.letToHave false in
/-- The absolute comparison is natural for compatible source and base charts with the chosen site unit. -/
theorem bigJFixed_absolute_composite_unit
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S))
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    {K : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
    (hj : J.base = schemeStackSmoothAtlas S) (hk : K.base = schemeStackSmoothAtlas S)
    {c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 B.toSchPseudofunctor) c)
    (ha : F.base = G.base) (hp : P.baseMap = eqToHom (congrArg SmoothAtlas.U ha)) :
    let a := G.base
    let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map).symm
    HEq P.baseComm ep →
    ∀ {w : (τ ≫ (g.vcomp h) : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor}
      (A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w),
      A.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) →
      HEq (P.comp U.chartComparison) (V.chartComparison.comp A) →
    let p := smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
      P.sourceMap P.sourceComm
    let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
    let t := Ringed (smoothAtlasCechMap h hB hS J.base G.base U.chartComparison.baseMap
      U.chartComparison.baseComm)
    let d := Ringed (presentationCechMap hX hB G)
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let T := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB G.base)
    let R' := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech Y hY.isAlgebraicStack F.source)
    ∀ (f₂ : RingedToposMorphism T R') (q₂ : RingedToposMorphism T T)
      (d₂ : RingedToposMorphism.Iso (d.comp (Ringed p)) (q₂.comp f₂))
      (l₂ : K.cotangentObject hY hS ⟶ (unboundedTotalDirectImage ε').obj
        (ringedToposCotangentComplex.{1} (t.comp f₂))),
      HEq (Ringed (presentationCechMap hY hB F)) f₂ → HEq (Ringed q) q₂ →
      HEq (P.totalSquares hX hY hB hB).1.choose_spec.choose d₂ →
      HEq (dmCotangentToCechComposite hY hB hS F K V.chartComparison) l₂ →
    ∃ iq : RingedToposMorphism.Iso q₂ (RingedToposMorphism.id _),
      HEq iq (bigJFixed_site_unit (representedSmoothCech B hB G.base)).choose ∧
      let σ := ringedToposIsoSymm (d₂.trans ((ringedToposCompWhiskerFirstIso iq f₂).trans
        (RingedToposMorphism.leftUnitor f₂)))
      let δ := (RingedToposMorphism.associator t d (Ringed p)).trans
        (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp f₂)).trans
          (ringedToposCompWhiskerSecondIso t σ)))
      let n := ringedToposCotangentDescendedMap _ ε' (inducedEtaleRingedToposMorphism τ hX hY)
        (Ringed p) (RingedToposMorphism.id _) (t.comp d) (t.comp f₂)
        (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose δ
      (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val ≫ l₂ =
        (dmStackDerivedPullback τ hX hY).map
          (dmCotangentToCechComposite hX hB hS G J U.chartComparison) ≫ n := by
  intro a u₀ ep he w A hA hcomp p q t d ε' T R' f₂ q₂ d₂ l₂ hf hq hd hl
  have eq := (relativeCechSquareSourceMap_identityAtlas hB (stackIdentity_isRepresentable B)
    G.base F.base ha P.baseMap hp P.baseComm he).1
  have aux (b b' : SmoothAtlas (schemeStack S).toSchPseudofunctor) (hb : b' = b)
      (k : b'.U ⟶ b.U) (hk : k = eqToHom (congrArg SmoothAtlas.U hb))
      (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ b'.map ≫ 𝟙 (schemeStack S).toSchPseudofunctor) :
      HEq (smoothAtlasCechMap (𝟙 (schemeStack S).toSchPseudofunctor) hS hS b b' k e)
        (𝟙 (representedSmoothCech (schemeStack S) hS b)) := by
    subst b' k
    refine (relativeCechSquareSourceMap_identityAtlas hS (stackIdentity_isRepresentable (schemeStack S))
      b b rfl _ rfl e ?_).1
    apply heq_of_eq
    exact Iso.ext ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _)
  have absId := aux J.base K.base (hk.trans hj.symm) A.baseMap hA A.baseComm
  have h₁ := bigJFixed_chart_paste_site hX hX hY hS hB hB P U.chartComparison
  have h₂ := bigJFixed_chart_paste_site hX hY hY hS hS hB V.chartComparison A
  have hp₁ := bigJFixed_relative_path_unit hX hX hY (𝟙 X.toSchPseudofunctor) τ
    _ _ _ _ _ _
    (U.chartComparison.totalSquares hX hX hS hB).2.choose_spec.choose_spec.choose
    (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    ((P.comp U.chartComparison).totalSquares hX hY hS hB).2.choose_spec.choose_spec.choose
    _ _ _ _ _ _ _ (RelativeDmCotangentPresentationMap.sourceMap_comp hX hX hY hS hB hB P U.chartComparison).2.1 _ _ _ h₁
    (by
      have cc := bigJFixed_descended_cell hX hX hY hS hB hB P U.chartComparison (Ringed (presentationCechMap hX hS J))
      dsimp only [representedSmoothCech, presentationCechMap, smoothAtlasCechMap,
        cechSiteHasDerivedCategory] at cc ⊢
      with_reducible_and_instances exact cc)
    (congrArg (representedSmoothCech B hB) ha) eq f₂ q₂ d₂ hf hq hd
  have hp₂ := bigJFixed_absolute_path hX hY hY τ (𝟙 Y.toSchPseudofunctor)
    _ _ _ _ _ _
    (A.totalSquares hX hY hS hS).2.choose_spec.choose_spec.choose
    (V.chartComparison.totalSquares hY hY hS hB).2.choose_spec.choose_spec.choose
    ((V.chartComparison.comp A).totalSquares hX hY hS hB).2.choose_spec.choose_spec.choose
    _ _ _ _ _ _ _ (RelativeDmCotangentPresentationMap.sourceMap_comp hX hY hY hS hS hB V.chartComparison A).2.1 _ _ _ h₂
    (by
      have cc := bigJFixed_descended_cell hX hY hY hS hS hB V.chartComparison A (Ringed (presentationCechMap hX hS J))
      dsimp only [representedSmoothCech, presentationCechMap, smoothAtlasCechMap,
        cechSiteHasDerivedCategory] at cc ⊢
      with_reducible_and_instances exact cc)
    (congrArg (representedSmoothCech (schemeStack S) hS) (hk.trans hj.symm)) absId
  obtain ⟨iq,hunit,hr⟩ := hp₁
  refine ⟨iq,hunit,?_⟩
  have hc := bigJFixed_pasted_heq hX hY hS hB (P.comp U.chartComparison) (V.chartComparison.comp A)
    ((Category.comp_id (obj := StackInGroupoids.{0}) τ).trans
      (Category.id_comp (obj := StackInGroupoids.{0}) τ).symm)
    ((Category.id_comp (obj := StackInGroupoids.{0}) h).trans
      (Category.comp_id (obj := StackInGroupoids.{0}) h).symm) hcomp
  have hpaths := hr.symm.trans (hc.trans hp₂)
  have hL := bigJFixed_chart_target_eq h hB hS G.base F.base ha J.base K.base hj hk
    U.chartComparison.baseMap V.chartComparison.baseMap U.chartComparison.baseComm
    V.chartComparison.baseComm f₂ (Ringed (presentationCechMap hY hB F)) hf
  let idCell := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (f.vcomp h)).trans
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (f.vcomp h)).symm
  have hw := (relativeDmCotangent_pasting hX hY hY hS hS hS τ (𝟙 _) (𝟙 _) (𝟙 _) w idCell J K K).2.2 A
  have hm := hw.trans (A.cotangentMap_def hX hY hS hS)
  exact bigJFixed_unit_finish hX hY τ _ _ _ _ _ _ _ l₂
    (congrArg (unboundedTotalDirectImage ε').obj hL) hl
    (bigJFixed_tower_iso hX hB hS G J U.chartComparison) hm
    (bigJFixed_tower_iso hY hB hS F K V.chartComparison) hpaths

end HodgeAtoms.Stack
