module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The point isomorphism for a presentation map, inner form: between the explicit
nested square points (the chart square point of the source square point, and the base
square point of the primed chart square point), by the coherence of the presentation
map at the second components of the point. The first component of the isomorphism is
the component of the stack square comparison cell `e` at the first component of the
point, between the definitional object equalities for compositions. -/
@[blueprint "relative_dm_cotangent_level_coherent_point_iso"]
theorem relativeDmCotangent_levelCoherent_pointIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    {n : SemiSimplexCategoryᵒᵖ} {W : Scheme.{u}ᵒᵖ}
    (z : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
      (𝟙 X'.toSchPseudofunctor) A'.source.map).obj ⟨W⟩) :
      let E1P : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨W⟩ :=
    (let θ (i : (Fin (n.unop.len + 1))) :
        ((Pseudofunctor.StrongTrans.id (F := X.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj z.fst) ≅
          (A.source.map.app ⟨W⟩).toFunctor.obj (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm) ⟨W⟩)).app z.fst ≪≫
        (g.app ⟨W⟩).toFunctor.mapIso
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
            congrFun z.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app
          (z.snd i)).symm
    ⟨(g.app ⟨W⟩).toFunctor.obj z.fst,
      fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)).app ⟨W⟩).toFunctor.obj (z.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let E2P : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S'.toSchPseudofunctor) A'.base.map).obj ⟨W⟩ :=
    (let θ (i : (Fin (n.unop.len + 1))) :
        ((Pseudofunctor.StrongTrans.id (F := S'.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj ((f'.app ⟨W⟩).toFunctor.obj z.fst) ≅
          (A'.base.map.app ⟨W⟩).toFunctor.obj (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A'.chartMap)).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) ⟨W⟩)).app z.fst ≪≫
        (f'.app ⟨W⟩).toFunctor.mapIso
          ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
            congrFun z.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A'.chartComm ⟨W⟩)).app
          (z.snd i)).symm
    ⟨(f'.app ⟨W⟩).toFunctor.obj z.fst,
      fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A'.chartMap)).app ⟨W⟩).toFunctor.obj (z.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let E1 : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨W⟩ :=
    (let θ (i : (Fin (n.unop.len + 1))) :
        ((Pseudofunctor.StrongTrans.id (F := S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj ((f.app ⟨W⟩).toFunctor.obj E1P.fst) ≅
          (A.base.map.app ⟨W⟩).toFunctor.obj (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.obj (E1P.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) ⟨W⟩)).app E1P.fst ≪≫
        (f.app ⟨W⟩).toFunctor.mapIso
          ⟨E1P.iso.hom i, E1P.iso.inv i, congrFun E1P.iso.hom_inv_id i,
            congrFun E1P.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app
          (E1P.snd i)).symm
    ⟨(f.app ⟨W⟩).toFunctor.obj E1P.fst,
      fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)).app ⟨W⟩).toFunctor.obj (E1P.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
      let E2 : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨W⟩ :=
    (let θ (i : (Fin (n.unop.len + 1))) :
        ((Pseudofunctor.StrongTrans.id (F := S.toSchPseudofunctor)).app ⟨W⟩).toFunctor.obj ((h.app ⟨W⟩).toFunctor.obj E2P.fst) ≅
          (A.base.map.app ⟨W⟩).toFunctor.obj (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)).app ⟨W⟩).toFunctor.obj (E2P.snd i)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm) ⟨W⟩)).app E2P.fst ≪≫
        (h.app ⟨W⟩).toFunctor.mapIso
          ⟨E2P.iso.hom i, E2P.iso.inv i, congrFun E2P.iso.hom_inv_id i,
            congrFun E2P.iso.inv_hom_id i⟩ ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.baseComm ⟨W⟩)).app
          (E2P.snd i)).symm
    ⟨(h.app ⟨W⟩).toFunctor.obj E2P.fst,
      fun i => (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)).app ⟨W⟩).toFunctor.obj (E2P.snd i)),
      ⟨fun i => (θ i).hom, fun i => (θ i).inv,
        funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩);
    ∃ Δ' : E1 ≅ E2,
      Δ'.hom.fst =
        eqToHom (rfl : (f.app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj z.fst) =
          ((g ≫ f).app ⟨W⟩).toFunctor.obj z.fst) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)).app z.fst).hom ≫
        eqToHom (rfl : ((f' ≫ h).app ⟨W⟩).toFunctor.obj z.fst =
          (h.app ⟨W⟩).toFunctor.obj ((f'.app ⟨W⟩).toFunctor.obj z.fst)) := by
  intro E1P E2P E1 E2
  obtain ⟨Δ', hΔ'h⟩ : ∃ Δ' : E1 ≅ E2,
      Δ'.hom.fst =
        eqToHom (rfl : (f.app ⟨W⟩).toFunctor.obj ((g.app ⟨W⟩).toFunctor.obj z.fst) =
          ((g ≫ f).app ⟨W⟩).toFunctor.obj z.fst) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)).app z.fst).hom ≫
        eqToHom (rfl : ((f' ≫ h).app ⟨W⟩).toFunctor.obj z.fst =
          (h.app ⟨W⟩).toFunctor.obj ((f'.app ⟨W⟩).toFunctor.obj z.fst)) := by
    dsimp only [E1, E2, E1P, E2P]
    let k := HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)
    let l := HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)
    let pc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)
    let qc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A'.chartMap)
    have chartCell : yoneda.map A'.chartMap ≫ yoneda.map P.baseMap =
        yoneda.map P.sourceMap ≫ yoneda.map A.chartMap := by
      simp only [← Functor.map_comp, P.chartsComm]
    let dChart : qc ≫ l ≅ k ≫ pc :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map A'.chartMap) (yoneda.map P.baseMap)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          chartCell) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map P.sourceMap) (yoneda.map A.chartMap)
    let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
    let dW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dChart ⟨W⟩)
    refine ⟨CategoricalPullback.mkIso (eW.app z.fst)
      ⟨fun i => (dW.app (z.snd i)).inv, fun i => (dW.app (z.snd i)).hom,
       funext fun i => (dW.app (z.snd i)).inv_hom_id,
       funext fun i => (dW.app (z.snd i)).hom_inv_id⟩ ?_, ?_⟩
    · funext i
      have hcoh := congrArg (fun (μ : _ ≅ _) =>
        (μ.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) P.coherent
      have heNat := eW.hom.naturality (z.iso.hom i)
      have hcell : ∀ {Y Z : SchPseudofunctor.{u}} (m : Y ⟶ Z) (y : Y.obj ⟨W⟩),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) m).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) m).symm) ⟨W⟩)).app y).hom = 𝟙 _ := by
        intro Y Z m y
        simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        exact Category.id_comp _
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (eW.app z.fst).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm) ⟨W⟩)).app _).hom ≫
          (h.app ⟨W⟩).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) ⟨W⟩)).app _).hom ≫
              (f'.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A'.chartComm ⟨W⟩)).app (z.snd i)).inv) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.baseComm ⟨W⟩)).app _).inv =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) ⟨W⟩)).app _).hom ≫
          (f.app ⟨W⟩).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm) ⟨W⟩)).app _).hom ≫
              (g.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).inv) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.chartComm ⟨W⟩)).app _).inv) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv
      rw [hcell h, hcell f', hcell f, hcell g]
      simp only [Functor.map_comp]
      erw [(h.app ⟨W⟩).toFunctor.map_id, (f.app ⟨W⟩).toFunctor.map_id]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc]
      erw [← heNat]
      simp only [Category.assoc]
      apply congrArg (((f.app ⟨W⟩).toFunctor.map ((g.app ⟨W⟩).toFunctor.map (z.iso.hom i))) ≫ ·)
      dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso,
        Bicategory.whiskerRightIso, Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom.toNatIso_hom,
        NatTrans.comp_app] at hcoh
      let sInv := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).inv
      let sHom := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).hom
      have hs : (f.app ⟨W⟩).toFunctor.map sHom ≫ (f.app ⟨W⟩).toFunctor.map sInv = 𝟙 _ := by
        rw [← Functor.map_comp]
        exact (congrArg _ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.sourceComm ⟨W⟩)).app (z.snd i)).hom_inv_id).trans ((f.app ⟨W⟩).toFunctor.map_id _)
      rw [← cancel_epi ((f.app ⟨W⟩).toFunctor.map sHom)]
      rw [← Category.assoc ((f.app ⟨W⟩).toFunctor.map sHom) ((f.app ⟨W⟩).toFunctor.map sInv), hs,
        Category.id_comp]
      have hd : (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv ≫
          (A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom = 𝟙 _ := by
        rw [← Functor.map_comp]
        exact (congrArg _ (dW.app (z.snd i)).inv_hom_id).trans ((A.base.map.app ⟨W⟩).toFunctor.map_id _)
      rw [← cancel_mono ((A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom)]
      rw [Category.assoc _ ((A.base.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv), hd,
        Category.comp_id]
      simp only [sHom, eW, dW, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
        Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv]
      change (((((f.app ⟨W⟩).toFunctor.map ((P.sourceComm.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) ≫
          ((𝟙 _ ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (h.app ⟨W⟩).toFunctor.map ((A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app (z.snd i))) ≫
          ((𝟙 _ ≫ (P.baseComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map ((dChart.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i))) =
        ((𝟙 _ ≫ (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _) at hcoh
      simp only [Category.assoc, Category.id_comp, Category.comp_id] at hcoh ⊢
      exact hcoh
    · simp only [eW, CategoricalPullback.mkIso_hom_fst, eqToHom_refl, Category.id_comp,
        Category.comp_id]
  exact ⟨Δ', hΔ'h⟩

end HodgeAtoms.Stack
