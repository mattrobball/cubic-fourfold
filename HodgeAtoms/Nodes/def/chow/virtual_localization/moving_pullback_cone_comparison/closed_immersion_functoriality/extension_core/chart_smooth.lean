module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_cancel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.two_fiber_product_right_api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_comparison_squares.smooth_of_smooth_comp
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open TauCeti.Stack.twoFiberProduct
universe u

/-- A smooth comparison of the ambient atlases induces a smooth source
comparison for a representable étale map of sources. -/
theorem coneSpecialization_chartSmooth
    {X B S Y : StackInGroupoids.{u}}
    {g : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {h : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {i : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {e : i ≫ f ≅ g ≫ h}
    {pG : RelativeDmCotangentPresentation g} {pF : RelativeDmCotangentPresentation f}
    (P : RelativeDmCotangentPresentationMap pF pG i h e)
    (hi : IsRepresentableWith (HoldsViaSome @Etale) i)
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    Smooth P.sourceMap := by
  let k : (schemeStack pG.source.U).toSchPseudofunctor ⟶ (schemeStack pF.source.U).toSchPseudofunctor := ofPresheafHom (yoneda.map P.sourceMap)
  let l : (schemeStack pG.base.U).toSchPseudofunctor ⟶ (schemeStack pF.base.U).toSchPseudofunctor := ofPresheafHom (yoneda.map P.baseMap)
  let p : (schemeStack pF.source.U).toSchPseudofunctor ⟶ (schemeStack pF.base.U).toSchPseudofunctor := ofPresheafHom (yoneda.map pF.chartMap)
  let q : (schemeStack pG.source.U).toSchPseudofunctor ⟶ (schemeStack pG.base.U).toSchPseudofunctor := ofPresheafHom (yoneda.map pG.chartMap)
  let z := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} g pG.base.map pG.source.map q pG.chartComm.symm
  let u₀ := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} f pF.base.map pF.source.map p
    pF.chartComm.symm
  have hz : IsRepresentableWith (HoldsViaSome @Etale) z := by
    obtain ⟨r, ex, es, he, hr, _⟩ := pG.etaleCover
    exact representableWith_comparisonLift _ _ _ _ _ r ex es he hr
  have hu : IsRepresentableWith (HoldsViaSome @Etale) u₀ := by
    obtain ⟨r, ex, es, he, hr, _⟩ := pF.etaleCover
    exact representableWith_comparisonLift _ _ _ _ _ r ex es he hr
  refine smooth_of_smooth_comp_etaleRep u₀ P.sourceMap hu ?_
  have hl := canonicalLift_of_atlasComparison (B := B) (S := S) h pF.base pG.base P.baseMap P.baseComm hlift
  have sm := smoothAtlasComparison_paste g h pF.base.map pG.base.map l P.baseComm z
    pG.source.isSmooth.2.1 hz hl
  let chartCell : yoneda.map pG.chartMap ≫ yoneda.map P.baseMap =
      yoneda.map P.sourceMap ≫ yoneda.map pF.chartMap := by
    simp only [← CategoryTheory.Functor.map_comp, P.chartsComm]
  let d : q ≫ l ≅ k ≫ p :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map pG.chartMap) (yoneda.map P.baseMap)).symm ≪≫
      eqToIso (congrArg (fun s => ofPresheafHom s) chartCell) ≪≫
        Pseudofunctor.ofPresheafMapComp (yoneda.map P.sourceMap) (yoneda.map pF.chartMap)
  let x := pG.source.map
  let a := pF.base.map
  let b := pG.base.map
  let c : (q ≫ l) ≫ a ≅ x ≫ g ≫ h :=
    associator (B := SchPseudofunctor.{u}) q l a ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) q P.baseComm ≪≫ (associator (B := SchPseudofunctor.{u}) q b h).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) pG.chartComm h ≪≫ associator (B := SchPseudofunctor.{u}) x g h
  let L := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} (g ≫ h) a x (q ≫ l) c.symm
  have hL : IsRepresentableWith (HoldsViaSome @Smooth) L := by
    have hh := chartComparison_iso_of_pointwise g h a b x x (q ≫ l) q (𝟙 _) l c
      pG.chartComm (leftUnitor (B := SchPseudofunctor.{u}) x ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) x).symm) P.baseComm (leftUnitor (B := SchPseudofunctor.{u}) (q ≫ l)).symm
    obtain ⟨iso₀⟩ := hh (by
      intro W v
      change (h.app W).toFunctor.map ((g.app W).toFunctor.map (𝟙 _ ≫ 𝟙 _)) ≫
        (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v) ≫
        (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v) ≫
        (a.app W).toFunctor.map (𝟙 _) =
        (((𝟙 _ ≫ (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v)) ≫ 𝟙 _) ≫
          (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v)) ≫ 𝟙 _
      simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
      erw [(a.app W).toFunctor.map_id _, Category.comp_id]
      rfl)
    exact isRepresentableWith_of_iso (iso₀ ≪≫ leftUnitor (B := SchPseudofunctor.{u}) L) sm
  have hi' : IsRepresentableWith (HoldsViaSome @Smooth) i := by
    refine ⟨hi.1, hi.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hi.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hr := twoFiberProduct_rightMap_isRepresentableWith a i e.symm
    pF.base.isSmooth.1 hi.2.1 hi.1 hi'
  let m := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} (g ≫ h) a
  let r := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} a f (fst.{u+1,u} a (g ≫ h)) (snd.{u+1,u} a (g ≫ h) ≫ i) (mapRightSquareIso.{u+1,u} a i e.symm)
  let s := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} a f
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence m
  let F := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence s
  have hm : IsRepresentableWith (HoldsViaSome @Smooth) (L ≫ m) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ E L).mp hL
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) (((L ≫ m) ≫ r) ≫ s) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ F _).mp
      (compositionRepresentableSmooth _ r hm hr)
  have hh := coneSpecialization_chartRight.{u+1,u} f (g ≫ h) a i e
    pF.source.map x p (q ≫ l) k pF.chartComm c P.sourceComm d
  suffices hc : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (v : (schemeStack pG.source.U).toSchPseudofunctor.obj W),
      (f.app W).toFunctor.map ((P.sourceComm.hom.as.app W).toNatTrans.app v) ≫
        (e.hom.as.app W).toNatTrans.app ((x.app W).toFunctor.obj v) ≫
        (c.inv.as.app W).toNatTrans.app v ≫
        (a.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) =
        (pF.chartComm.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj v) by
    obtain ⟨iso₁⟩ := hh hc
    exact isRepresentableWith_of_iso iso₁ hs
  intro W v
  have hw := congrArg (fun t => (t.hom.as.app W).toNatTrans.app v) P.coherent
  change ((((f.app W).toFunctor.map ((P.sourceComm.hom.as.app W).toNatTrans.app v) ≫
      ((𝟙 _ ≫ (e.hom.as.app W).toNatTrans.app ((x.app W).toFunctor.obj v)) ≫ 𝟙 _)) ≫
      (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v)) ≫
      ((𝟙 _ ≫ (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v)) ≫ 𝟙 _)) ≫
      (pF.base.map.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) =
    (𝟙 _ ≫ (pF.chartComm.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj v)) ≫ 𝟙 _ at hw
  change (f.app W).toFunctor.map ((P.sourceComm.hom.as.app W).toNatTrans.app v) ≫
        (e.hom.as.app W).toNatTrans.app ((x.app W).toFunctor.obj v) ≫
        ((((𝟙 _ ≫ (h.app W).toFunctor.map ((pG.chartComm.inv.as.app W).toNatTrans.app v)) ≫ 𝟙 _) ≫
          (P.baseComm.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v)) ≫ 𝟙 _) ≫
        (a.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) = _
  simp only [Category.comp_id, Category.id_comp] at hw ⊢
  erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc] at hw
  erw [Category.id_comp, Category.assoc]
  exact hw

end HodgeAtoms.Stack
