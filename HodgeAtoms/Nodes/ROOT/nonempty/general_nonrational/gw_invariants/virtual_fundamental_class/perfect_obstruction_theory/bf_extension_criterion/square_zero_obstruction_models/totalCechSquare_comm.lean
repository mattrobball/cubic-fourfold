module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
/-- For a coherent commutative square of maps between smooth scheme atlases over a
2-commutative square of algebraic stacks, the induced square of strictified Čech diagrams
commutes strictly. -/
@[blueprint "total_cech_square_comm"]
theorem totalCechSquare_comm
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (aX : SmoothAtlas X.toSchPseudofunctor)
    (aX' : SmoothAtlas X'.toSchPseudofunctor)
    (aS : SmoothAtlas S.toSchPseudofunctor)
    (aS' : SmoothAtlas S'.toSchPseudofunctor)
    (sourceMap : aX'.U ⟶ aX.U) (baseMap : aS'.U ⟶ aS.U)
    (sourceComm : SchemeMap sourceMap ≫ aX.map ≅ aX'.map ≫ g)
    (baseComm : SchemeMap baseMap ≫ aS.map ≅ aS'.map ≫ h)
    (chartMap : aX.U ⟶ aS.U) (chartMap' : aX'.U ⟶ aS'.U)
    (chartComm : SchemeMap chartMap ≫ aS.map ≅ aX.map ≫ f)
    (chartComm' : SchemeMap chartMap' ≫ aS'.map ≅ aX'.map ≫ f')
    (chartsComm : sourceMap ≫ chartMap = chartMap' ≫ baseMap)
    (coherent :
      let k := SchemeMap sourceMap
      let l := SchemeMap baseMap
      let p := SchemeMap chartMap
      let q := SchemeMap chartMap'
      let chartCell : yoneda.map chartMap' ≫ yoneda.map baseMap =
          yoneda.map sourceMap ≫ yoneda.map chartMap := by
        simp only [← Functor.map_comp, chartsComm]
      let d : q ≫ l ≅ k ≫ p :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map chartMap') (yoneda.map baseMap)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map sourceMap) (yoneda.map chartMap)
      let src := aX.map
      let src' := aX'.map
      let tgt := aS.map
      let tgt' := aS'.map
      let acrossSource : (k ≫ src) ≫ f ≅ (src' ≫ g) ≫ f :=
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sourceComm f
      let a₁ : (src' ≫ g) ≫ f ≅ src' ≫ (g ≫ f) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) src' g f
      let a₂ : src' ≫ (g ≫ f) ≅ src' ≫ (f' ≫ h) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) src' e
      let a₃ : (src' ≫ f') ≫ h ≅ src' ≫ (f' ≫ h) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) src' f' h
      let acrossStack := (a₁.trans a₂).trans a₃.symm
      let acrossPrime : (src' ≫ f') ≫ h ≅ (q ≫ tgt') ≫ h :=
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) chartComm'.symm h
      let b₁ : (q ≫ tgt') ≫ h ≅ q ≫ (tgt' ≫ h) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) q tgt' h
      let b₂ : q ≫ (l ≫ tgt) ≅ q ≫ (tgt' ≫ h) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseComm
      let b₃ : (q ≫ l) ≫ tgt ≅ q ≫ (l ≫ tgt) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) q l tgt
      let acrossBase := (b₁.trans b₂.symm).trans b₃.symm
      let acrossChart : (q ≫ l) ≫ tgt ≅ (k ≫ p) ≫ tgt :=
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d tgt
      let c₁ : (k ≫ src) ≫ f ≅ k ≫ (src ≫ f) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) k src f
      let c₂ : k ≫ (p ≫ tgt) ≅ k ≫ (src ≫ f) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k chartComm
      let c₃ : (k ≫ p) ≫ tgt ≅ k ≫ (p ≫ tgt) :=
        Bicategory.associator (B := SchPseudofunctor.{u}) k p tgt
      let direct := (c₁.trans c₂.symm).trans c₃.symm
      (((acrossSource.trans acrossStack).trans acrossPrime).trans acrossBase).trans acrossChart =
        direct) :
    let source := smoothAtlasCechMap g hX' hX aX aX' sourceMap sourceComm
    let base := smoothAtlasCechMap h hS' hS aS aS' baseMap baseComm
    let chart := smoothAtlasCechMap f hX hS aS aX chartMap chartComm
    let chart' := smoothAtlasCechMap f' hX' hS' aS' aX' chartMap' chartComm'
    source ≫ chart = chart' ≫ base := by
  intro source base chart chart'
  have hw :
      let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
      let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
      let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
      let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
      let hId := stackIdentity_isRepresentable X
      let hId' := stackIdentity_isRepresentable X'
      let hIdS := stackIdentity_isRepresentable S
      let hIdS' := stackIdentity_isRepresentable S'
      let cell : g ≫ idX ≅ idX' ≫ g :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
      let cellS : h ≫ idS ≅ idS' ≫ h :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
      let cellF : f ≫ idS ≅ idX ≫ f :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
      let cellF' : f' ≫ idS' ≅ idX' ≫ f' :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
      let p := relativeCechSquareSourceMap hX hX' idX idX' hId hId' g g cell
        aX aX' sourceMap sourceComm
      let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
        aS aS' baseMap baseComm
      let d := relativeCechSquareSourceMap hS hX idS idX
        hIdS hId f f cellF aS aX chartMap chartComm
      let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
        hIdS' hId' f' f' cellF' aS' aX' chartMap' chartComm'
      p ≫ d = d' ≫ q := by
    intro idX idX' idS idS' hId hId' hIdS hIdS' cell cellS cellF cellF' p q d d'
    obtain ⟨_, vp⟩ :=
      relativeCechSquareSourceMap_hasPoints hX hX' idX idX' hId hId' g g cell
        aX aX' sourceMap sourceComm
    obtain ⟨_, vq⟩ :=
      relativeCechSquareSourceMap_hasPoints hS hS' idS idS' hIdS hIdS' h h cellS
        aS aS' baseMap baseComm
    obtain ⟨_, vd⟩ :=
      relativeCechSquareSourceMap_hasPoints hS hX idS idX hIdS hId f f cellF
        aS aX chartMap chartComm
    obtain ⟨_, vd'⟩ :=
      relativeCechSquareSourceMap_hasPoints hS' hX' idS' idX' hIdS' hId' f' f' cellF'
        aS' aX' chartMap' chartComm'
    rw [relativeCechSquareHasPoints_iff] at vp vq vd vd'
    apply NatTrans.ext
    funext n
    apply ObjectProperty.hom_ext
    ext W x
    let MS := (relativeCechAlgebraicSpaceModels hS idS hIdS aS n).1.2
    let MS' := (relativeCechAlgebraicSpaceModels hS' idS' hIdS' aS' n).1.2
    let MX := (relativeCechAlgebraicSpaceModels hX idX hId aX n).1.2
    let MX' := (relativeCechAlgebraicSpaceModels hX' idX' hId' aX' n).1.2
    let I := Fin (n.unop.len + 1)
    let z := (MX'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    let xP := (p.app n).hom.app W x
    let xD' := (d'.app n).hom.app W x
    have hpIso : (MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xP⟩⟩ ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} cell sourceComm I ⟨W⟩ z := ((vp n W).1 x).some
    have hdIso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(d.app n).hom.app W xP⟩⟩ ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF chartComm I ⟨W⟩ ((MX.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xP⟩⟩) :=
      ((vd n W).1 xP).some
    have hd'Iso : (MS'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xD'⟩⟩ ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF' chartComm' I ⟨W⟩ z := ((vd' n W).1 x).some
    have hqIso : (MS.inv.app ⟨W⟩).toFunctor.obj ⟨⟨(q.app n).hom.app W xD'⟩⟩ ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} cellS baseComm I ⟨W⟩ ((MS'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨xD'⟩⟩) :=
      ((vq n W).1 xD').some
    have mapPoint : ∀ {F G F' G' H H' : SchPseudofunctor.{u}}
        {φ : F ⟶ G} {φ' : F' ⟶ G'} {ψ : G' ⟶ G} {ψ' : F' ⟶ F}
        {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
        (comm : ψ' ≫ φ ≅ φ' ≫ ψ) (eb : b ≫ t ≅ t' ≫ ψ)
        {y₁ y₂ : (relativeCechLevel.{u + 1, u, u, u + 1} I φ' t').obj ⟨W⟩}
        (α : y₁ ≅ y₂),
        relativeCechSquarePoint.{u + 1, u, u, u + 1} comm eb I ⟨W⟩ y₁ ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1} comm eb I ⟨W⟩ y₂ := by
      intro F G F' G' H H' φ φ' ψ ψ' t t' b comm eb y₁ y₂ α
      rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
      let αL : y₁.fst ≅ y₂.fst :=
        ⟨α.hom.fst, α.inv.fst, congrArg CategoricalPullback.Hom.fst α.hom_inv_id,
          congrArg CategoricalPullback.Hom.fst α.inv_hom_id⟩
      let αR : y₁.snd ≅ y₂.snd :=
        ⟨α.hom.snd, α.inv.snd, congrArg CategoricalPullback.Hom.snd α.hom_inv_id,
          congrArg CategoricalPullback.Hom.snd α.inv_hom_id⟩
      refine CategoricalPullback.mkIso ((ψ'.app ⟨W⟩).toFunctor.mapIso αL)
        ⟨fun i => (b.app ⟨W⟩).toFunctor.map (αR.hom i),
         fun i => (b.app ⟨W⟩).toFunctor.map (αR.inv i),
         funext fun i => by
           change (b.app ⟨W⟩).toFunctor.map (αR.hom i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.inv i) = 𝟙 _
           rw [← Functor.map_comp]
           exact (congrArg _ (congrFun αR.hom_inv_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _),
         funext fun i => by
           change (b.app ⟨W⟩).toFunctor.map (αR.inv i) ≫ (b.app ⟨W⟩).toFunctor.map (αR.hom i) = 𝟙 _
           rw [← Functor.map_comp]
           exact (congrArg _ (congrFun αR.inv_hom_id i)).trans ((b.app ⟨W⟩).toFunctor.map_id _)⟩ ?_
      funext i
      let cW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)
      let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨W⟩)
      have hnatC := cW.hom.naturality α.hom.fst
      have hnatE := eW.inv.naturality (α.hom.snd i)
      have hwα : (φ'.app ⟨W⟩).toFunctor.map α.hom.fst ≫ y₂.iso.hom i =
          y₁.iso.hom i ≫ (t'.app ⟨W⟩).toFunctor.map (α.hom.snd i) := congrFun α.hom.w i
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (φ.app ⟨W⟩).toFunctor.map ((ψ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
          (cW.hom.app y₂.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i) ≫ eW.inv.app (y₂.snd i)) =
        (cW.hom.app y₁.fst ≫ (ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
          (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
      rw [← Category.assoc]
      erw [hnatC]
      rw [Category.assoc, Category.assoc]
      apply congrArg (cW.hom.app y₁.fst ≫ ·)
      rw [← Category.assoc]
      change ((ψ.app ⟨W⟩).toFunctor.map ((φ'.app ⟨W⟩).toFunctor.map α.hom.fst) ≫
          (ψ.app ⟨W⟩).toFunctor.map (y₂.iso.hom i)) ≫ eW.inv.app (y₂.snd i) =
        ((ψ.app ⟨W⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
          (t.app ⟨W⟩).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (α.hom.snd i))
      rw [← Functor.map_comp, hwα, Functor.map_comp, Category.assoc]
      erw [hnatE]
      rw [Category.assoc]
      rfl
    have hpt : relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF chartComm I ⟨W⟩
          (relativeCechSquarePoint.{u + 1, u, u, u + 1} cell sourceComm I ⟨W⟩ z) ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} cellS baseComm I ⟨W⟩
          (relativeCechSquarePoint.{u + 1, u, u, u + 1} cellF' chartComm' I ⟨W⟩ z) := by
      simp only [relativeCechSquarePoint_eq]
      let k := HodgeAtoms.Stack.ofPresheafHom (yoneda.map sourceMap)
      let l := HodgeAtoms.Stack.ofPresheafHom (yoneda.map baseMap)
      let pc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map chartMap)
      let qc := HodgeAtoms.Stack.ofPresheafHom (yoneda.map chartMap')
      have chartCell : yoneda.map chartMap' ≫ yoneda.map baseMap =
          yoneda.map sourceMap ≫ yoneda.map chartMap := by
        simp only [← Functor.map_comp, chartsComm]
      let dChart : qc ≫ l ≅ k ≫ pc :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map chartMap') (yoneda.map baseMap)).symm ≪≫
          eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
            chartCell) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map sourceMap) (yoneda.map chartMap)
      let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
      let dW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp dChart ⟨W⟩)
      refine CategoricalPullback.mkIso (eW.app z.fst)
        ⟨fun i => (dW.app (z.snd i)).inv, fun i => (dW.app (z.snd i)).hom,
         funext fun i => (dW.app (z.snd i)).inv_hom_id,
         funext fun i => (dW.app (z.snd i)).hom_inv_id⟩ ?_
      funext i
      have hcoh := congrArg (fun (μ : _ ≅ _) =>
        (μ.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) coherent
      have heNat := eW.hom.naturality (z.iso.hom i)
      have hcell : ∀ {Y Z : SchPseudofunctor.{u}} (m : Y ⟶ Z) (y : Y.obj ⟨W⟩),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) m).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) m).symm) ⟨W⟩)).app y).hom = 𝟙 _ := by
        intro Y Z m y
        simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        exact Category.id_comp _
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (eW.app z.fst).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellS ⟨W⟩)).app _).hom ≫
          (h.app ⟨W⟩).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF' ⟨W⟩)).app _).hom ≫
              (f'.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp chartComm' ⟨W⟩)).app (z.snd i)).inv) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseComm ⟨W⟩)).app _).inv =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellF ⟨W⟩)).app _).hom ≫
          (f.app ⟨W⟩).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨W⟩)).app _).hom ≫
              (g.app ⟨W⟩).toFunctor.map (z.iso.hom i) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sourceComm ⟨W⟩)).app (z.snd i)).inv) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp chartComm ⟨W⟩)).app _).inv) ≫
          (aS.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv
      rw [hcell h, hcell f', hcell f, hcell g]
      simp only [Functor.map_comp]
      erw [(h.app ⟨W⟩).toFunctor.map_id, (f.app ⟨W⟩).toFunctor.map_id]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc]
      erw [← heNat]
      simp only [Category.assoc]
      apply congrArg (((f.app ⟨W⟩).toFunctor.map ((g.app ⟨W⟩).toFunctor.map (z.iso.hom i))) ≫ ·)
      dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
        Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom.toNatIso_hom, NatTrans.comp_app] at hcoh
      let sInv := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sourceComm ⟨W⟩)).app (z.snd i)).inv
      let sHom := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sourceComm ⟨W⟩)).app (z.snd i)).hom
      have hs : (f.app ⟨W⟩).toFunctor.map sHom ≫ (f.app ⟨W⟩).toFunctor.map sInv = 𝟙 _ := by
        rw [← Functor.map_comp]
        exact (congrArg _ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sourceComm ⟨W⟩)).app (z.snd i)).hom_inv_id).trans ((f.app ⟨W⟩).toFunctor.map_id _)
      rw [← cancel_epi ((f.app ⟨W⟩).toFunctor.map sHom)]
      rw [← Category.assoc ((f.app ⟨W⟩).toFunctor.map sHom) ((f.app ⟨W⟩).toFunctor.map sInv), hs, Category.id_comp]
      have hd : (aS.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv ≫
          (aS.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom = 𝟙 _ := by
        rw [← Functor.map_comp]
        exact (congrArg _ (dW.app (z.snd i)).inv_hom_id).trans ((aS.map.app ⟨W⟩).toFunctor.map_id _)
      rw [← cancel_mono ((aS.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).hom)]
      rw [Category.assoc _ ((aS.map.app ⟨W⟩).toFunctor.map (dW.app (z.snd i)).inv), hd, Category.comp_id]
      simp only [sHom, eW, dW, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
        Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv]
      change (((((f.app ⟨W⟩).toFunctor.map ((sourceComm.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i)) ≫
          ((𝟙 _ ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (h.app ⟨W⟩).toFunctor.map ((chartComm'.inv.as.app ⟨W⟩).toNatTrans.app (z.snd i))) ≫
          ((𝟙 _ ≫ (baseComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (aS.map.app ⟨W⟩).toFunctor.map ((dChart.hom.as.app ⟨W⟩).toNatTrans.app (z.snd i))) =
        ((𝟙 _ ≫ (chartComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _) at hcoh
      simp only [Category.assoc, Category.id_comp, Category.comp_id] at hcoh ⊢
      exact hcoh
    let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp MS.counit ⟨W⟩)
    have δtot := hdIso ≪≫ mapPoint cellF chartComm hpIso ≪≫ hpt ≪≫
      (mapPoint cellS baseComm hd'Iso).symm ≪≫ hqIso.symm
    exact hom_eq (relativeCechAlgebraicSpaceModels hS idS hIdS aS n).1.1.obj (T := W.unop)
      (((counit.app ⟨⟨(d.app n).hom.app W xP⟩⟩).symm ≪≫
        (MS.hom.app ⟨W⟩).toFunctor.mapIso δtot ≪≫
        counit.app ⟨⟨(q.app n).hom.app W xD'⟩⟩).hom)
  exact hw

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
