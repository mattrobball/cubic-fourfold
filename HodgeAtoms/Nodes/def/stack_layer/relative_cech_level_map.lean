module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_projection_public.toTarget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the original map to the source object in each fibre, keeping the lifts.
For restriction along a base morphism, the naturality isomorphism is that of the
original map on the source and the identity on every lift. -/
@[blueprint "relative_cech_level_map"]
def relativeCechLevelMap (I : Type) (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechLevel.{_, _, w, z} I f t ⟶ relativeCechLevel.{_, _, w, z} I (𝟙 G) t where
  app a := (RelativeCechFibre.toTarget (f.app a).toFunctor (t.app a).toFunctor I).toCatHom
  naturality {a b} k := Cat.Hom.isoMk (NatIso.ofComponents (fun x => by
    let ζ := (Cat.Hom.toNatIso (f.naturality k)).app x.fst
    refine CategoricalPullback.mkIso ζ (Iso.refl _) ?_
    funext i
    let χ := (G.map k).toFunctor.map (x.iso.hom i)
    let τ := (t.naturality k).inv.toNatTrans.app (x.snd i)
    let fI := f ≫ relativeCechPowerDiagonal I G
    let tI := relativeCechPowerHom I t
    let gI := (𝟙 G) ≫ relativeCechPowerDiagonal I G
    let x' := (RelativeCechFibre.toTarget (f.app a).toFunctor (t.app a).toFunctor I).obj x
    have h₁ := congrFun (twoFibreProduct_map_obj_iso_hom.{w, z} fI tI k.as x) i
    have h₂ := congrFun (twoFibreProduct_map_obj_iso_hom.{w, z} gI tI k.as x') i
    have h₁' : (((relativeCechLevel.{_, _, w, z} I f t).map k).toFunctor.obj x).iso.hom i =
        ζ.hom ≫ χ ≫ τ := by
      change _ = (𝟙 _ ≫ ζ.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ χ ≫ τ at h₁
      simp only [Category.id_comp, Category.comp_id] at h₁
      exact h₁
    have h₂' : (((relativeCechLevel.{_, _, w, z} I (𝟙 G) t).map k).toFunctor.obj x').iso.hom i =
        χ ≫ τ := by
      change _ = (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ χ ≫ τ at h₂
      simp only [Category.id_comp] at h₂
      exact h₂
    change ζ.hom ≫ (((relativeCechLevel.{_, _, w, z} I (𝟙 G) t).map k).toFunctor.obj x').iso.hom i =
      (((relativeCechLevel.{_, _, w, z} I f t).map k).toFunctor.obj x).iso.hom i ≫
        (t.app b).toFunctor.map (𝟙 (H.map k |>.toFunctor.obj (x.snd i)))
    have hid := (t.app b).toFunctor.map_id ((H.map k).toFunctor.obj (x.snd i))
    rw [h₁', h₂', hid]
    erw [Category.comp_id])
    (by
      intro x y φ
      apply CategoricalPullback.hom_ext
      · exact (f.naturality k).hom.toNatTrans.naturality φ.fst
      · funext i
        change (H.map k).toFunctor.map (φ.snd i) ≫ 𝟙 _ =
          𝟙 _ ≫ (H.map k).toFunctor.map (φ.snd i)
        rw [Category.comp_id, Category.id_comp]))
  naturality_naturality := by
    intro a b k l e
    obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    apply CategoricalPullback.hom_ext
    · let p := (f.naturality k).hom.toNatTrans.app x.fst
      let Q := (f.app b).toFunctor
      change Q.map (𝟙 _) ≫ p = p ≫ 𝟙 _
      simp
    · funext i
      change 𝟙 _ ≫ 𝟙 ((H.map k).toFunctor.obj (x.snd i)) = 𝟙 _ ≫ 𝟙 _
      rfl
  naturality_id a := by
    ext x
    let fI := f ≫ relativeCechPowerDiagonal I G
    let gI := (𝟙 G) ≫ relativeCechPowerDiagonal I G
    let tI := relativeCechPowerHom I t
    let x' := (RelativeCechFibre.toTarget (f.app a).toFunctor (t.app a).toFunctor I).obj x
    let iF := (twoFibreProductMapId.{w, z} fI tI a.as).hom.app x
    let iG := (twoFibreProductMapId.{w, z} gI tI a.as).hom.app x'
    have hF := twoFibreProductMapId_app.{w, z} fI tI a.as x
    have hG := twoFibreProductMapId_app.{w, z} gI tI a.as x'
    apply CategoricalPullback.hom_ext
    · let p := (f.naturality (𝟙 a)).hom.toNatTrans.app x.fst
      change p ≫ iG.fst = (f.app a).toFunctor.map iF.fst ≫ 𝟙 _ ≫ 𝟙 _
      have h := congrArg (fun m => m.toNatTrans.app x.fst) (f.naturality_id a)
      change p ≫ (G.mapId a).hom.toNatTrans.app x'.fst =
        (f.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app x.fst) ≫ 𝟙 _ ≫ 𝟙 _ at h
      have hF' : iF.fst = (F.mapId a).hom.toNatTrans.app x.fst := hF.1
      have hG' : iG.fst = (G.mapId a).hom.toNatTrans.app x'.fst := hG.1
      rw [hF', hG']
      exact h
    · funext i
      change 𝟙 _ ≫ iG.snd i = iF.snd i ≫ 𝟙 _ ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using
        (congrFun hG.2.1 i).trans (congrFun hF.2.1 i).symm
  naturality_comp {a b c} k l := by
    ext x
    let fI := f ≫ relativeCechPowerDiagonal I G
    let gI := (𝟙 G) ≫ relativeCechPowerDiagonal I G
    let tI := relativeCechPowerHom I t
    let x' := (RelativeCechFibre.toTarget (f.app a).toFunctor (t.app a).toFunctor I).obj x
    let cF := (TauCeti.Stack.twoFiberProduct.mapCompIso.{z, w} fI tI k.as l.as (k.as ≫ l.as) rfl).hom.app x
    let cG := (TauCeti.Stack.twoFiberProduct.mapCompIso.{z, w} gI tI k.as l.as (k.as ≫ l.as) rfl).hom.app x'
    have hF := twoFibreProductMapComp_app.{w, z} fI tI k.as l.as x
    have hG := twoFibreProductMapComp_app.{w, z} gI tI k.as l.as x'
    apply CategoricalPullback.hom_ext
    · let p := (f.naturality (k ≫ l)).hom.toNatTrans.app x.fst
      let q := (f.naturality l).hom.toNatTrans.app ((F.map k).toFunctor.obj x.fst)
      let r := (G.map l).toFunctor.map ((f.naturality k).hom.toNatTrans.app x.fst)
      change p ≫ cG.fst = (f.app c).toFunctor.map cF.fst ≫ 𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _
      have h := congrArg (fun m => m.toNatTrans.app x.fst) (f.naturality_comp k l)
      change p ≫ (G.mapComp k l).hom.toNatTrans.app x'.fst =
        (f.app c).toFunctor.map ((F.mapComp k l).hom.toNatTrans.app x.fst) ≫
          𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _ at h
      have hF' : cF.fst = (F.mapComp k l).hom.toNatTrans.app x.fst := hF.1
      have hG' : cG.fst = (G.mapComp k l).hom.toNatTrans.app x'.fst := hG.1
      rw [hF', hG']
      exact h
    · funext i
      let y := (H.map k).toFunctor.obj (x.snd i)
      change 𝟙 _ ≫ cG.snd i =
        cF.snd i ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (H.map l).toFunctor.map (𝟙 y) ≫ 𝟙 _
      rw [(H.map l).toFunctor.map_id y]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
        Category.comp_id, Category.comp_id]
      exact (congrFun hG.2.1 i).trans (congrFun hF.2.1 i).symm

end HodgeAtoms.Stack
