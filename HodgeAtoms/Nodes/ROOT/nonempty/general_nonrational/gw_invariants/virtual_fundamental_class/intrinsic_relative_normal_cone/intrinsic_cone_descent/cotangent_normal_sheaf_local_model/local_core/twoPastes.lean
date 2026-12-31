module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pastedSquare.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_composite
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false in
/-- Two factorizations of the same pullback yield compatible comparisons
on complexes, also after composing with a map of complexes. -/
theorem cochainSquare_two_pastes
    {C C' Cm Cn : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory Cn]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {Jn : GrothendieckTopology Cn}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify Jm AddCommGrpCat.{w}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Jn.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify Jn AddCommGrpCat.{w}] [Jn.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {Bn : Sheaf Jn CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    {p : RingedToposMorphism RA RB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    (σ : RingedToposMorphism.Iso p (p₁.comp p₂))
    (ρ : RingedToposMorphism.Iso p (p₃.comp p₄))
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄)) (he : σ.trans sq = ρ)
    [(modulePullback RA RB p).Additive]
    [(modulePullback RA Bm p₁).Additive] [(modulePullback Bm RB p₂).Additive]
    [(modulePullback RA Bn p₃).Additive] [(modulePullback Bn RB p₄).Additive]
    [(modulePullback RA RB (p₁.comp p₂)).Additive] [(modulePullback RA RB (p₃.comp p₄)).Additive]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf RA)) ℤ)
    {Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf Bn)) ℤ}
    (n : ((modulePullback RA Bn p₃).mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ Y) :
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso p₁ p₂)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso ρ).trans (modulePullbackCompIso p₃ p₄)).symm (ComplexShape.up ℤ)
    let W := (modulePullback Bn RB p₄).mapHomologicalComplex (ComplexShape.up ℤ)
    (ringedToposTotalLeftPullback Bm RB p₂).map ((ringedToposPullbackCochainComparison RA Bm p₁).app X) ≫
      (ringedToposPullbackCochainComparison Bm RB p₂).app
        (((modulePullback RA Bm p₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      DerivedCategory.Q.map (r.hom.app X ≫ t.inv.app X ≫ W.map n) =
    (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app (DerivedCategory.Q.obj X) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map
        ((ringedToposPullbackCochainComparison RA Bn p₃).app X ≫ DerivedCategory.Q.map n) ≫
      (ringedToposPullbackCochainComparison Bn RB p₄).app Y := by
  intro r t W
  let h0 := (ringedToposTotalLeftPullback_coherence.2.1 p).choose_spec
  let h1 := (ringedToposTotalLeftPullback_coherence.2.1 p₁).choose_spec
  let h2 := (ringedToposTotalLeftPullback_coherence.2.1 p₂).choose_spec
  let h3 := (ringedToposTotalLeftPullback_coherence.2.1 p₃).choose_spec
  let h4 := (ringedToposTotalLeftPullback_coherence.2.1 p₄).choose_spec
  let h5 := (ringedToposTotalLeftPullback_coherence.2.1 (p₁.comp p₂)).choose_spec
  let h6 := (ringedToposTotalLeftPullback_coherence.2.1 (p₃.comp p₄)).choose_spec
  have hL := actionCochainComparisonComp p₁ p₂ p σ X
  have hR := actionCochainComparisonComp p₃ p₄ p ρ X
  have hn := (ringedToposPullbackCochainComparison Bn RB p₄).naturality n
  simp only [Functor.comp_map] at hn
  have hp := congrArg (fun z => z.app (DerivedCategory.Q.obj X)) (pastedPullbackSquare σ sq)
  rw [he, NatTrans.comp_app, ringedToposPastedPullbackComp_inv,
    ringedToposPastedPullbackComp_inv] at hp
  dsimp only [Iso.trans_hom] at hL hR
  apply (cancel_epi (((totalPullbackTwoMorphismComparison σ).hom ≫
    (totalPullbackCompositionComparison p₁ p₂).hom).app (DerivedCategory.Q.obj X))).mp
  rw [← Category.assoc _ _ ((ringedToposTotalLeftPullback Bn RB p₄).map _ ≫ _), hp,
    Functor.map_comp _ _ (DerivedCategory.Q.map n), Category.assoc, hn, reassoc_of% hR,
    reassoc_of% hL]
  simp only [r, t, W, ← DerivedCategory.Q.map_comp, Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack.CotangentLocal
