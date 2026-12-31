module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public section

namespace HodgeAtoms.Stack
open CategoryTheory Bicategory Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of atlas points can be chosen with prescribed first projection. -/
theorem relativeCechAtlasPoint_paste_fst
    {C : Type u} [Category.{v} C]
    {X Y Z A B D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {a : A ⟶ X} {b : B ⟶ Y} {d : D ⟶ Z}
    {g : Y ⟶ X} {h : Z ⟶ Y} {k : B ⟶ A} {l : D ⟶ B} {m : D ⟶ A}
    (e : k ≫ a ≅ b ≫ g) (f : l ≫ b ≅ d ≫ h)
    (r : m ≫ a ≅ d ≫ h ≫ g) (s : m ≅ l ≫ k)
    (hr : r = ((((whiskerRightIso s a ≪≫ (α_ l k a)) ≪≫
        whiskerLeftIso l e) ≪≫ (α_ l b g).symm) ≪≫ whiskerRightIso f g) ≪≫ (α_ d h g))
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u,v,w,z} I (𝟙 Z) d).obj W)
    (y : (relativeCechLevel.{u,v,w,z} I (𝟙 Y) b).obj W)
    (δ : y ≅ relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) f I W x) :
    ∃ ε : relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm) e I W y ≅
      relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor (h ≫ g) ≪≫ (Bicategory.leftUnitor (h ≫ g)).symm) r I W x,
      HEq ε.inv.fst ((g.app W).toFunctor.map δ.inv.fst) := by
  revert δ
  rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
  intro δ
  let G := (g.app W).toFunctor
  let H := (h.app W).toFunctor
  let K := (k.app W).toFunctor
  let L := (l.app W).toFunctor
  let T := (a.app W).toFunctor
  let U := (b.app W).toFunctor
  let E := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)
  let F := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f W)
  let S := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s W)
  let left : y.fst ≅ H.obj x.fst :=
    ⟨δ.hom.fst, δ.inv.fst, congrArg CategoricalPullback.Hom.fst δ.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst δ.inv_hom_id⟩
  let right (i : I) : y.snd i ≅ L.obj (x.snd i) :=
    ⟨δ.hom.snd i, δ.inv.snd i,
      congrFun (congrArg CategoricalPullback.Hom.snd δ.hom_inv_id) i,
      congrFun (congrArg CategoricalPullback.Hom.snd δ.inv_hom_id) i⟩
  let lift (i : I) := K.mapIso (right i) ≪≫ (S.app (x.snd i)).symm
  refine ⟨CategoricalPullback.mkIso (G.mapIso left)
    ⟨fun i => (lift i).hom, fun i => (lift i).inv,
      funext fun i => (lift i).hom_inv_id, funext fun i => (lift i).inv_hom_id⟩ ?_, HEq.rfl⟩
  funext i
  have unit {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}} (j : P ⟶ Q) (v : P.obj W) :
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (Bicategory.rightUnitor j ≪≫ (Bicategory.leftUnitor j).symm) W)).hom.app v =
        𝟙 ((j.app W).toFunctor.obj v) := by
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact Category.id_comp (𝟙 ((j.app W).toFunctor.obj v))
  have paste : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r W)).inv.app (x.snd i) =
      𝟙 _ ≫ G.map (F.inv.app (x.snd i)) ≫ 𝟙 _ ≫ E.inv.app (L.obj (x.snd i)) ≫
        𝟙 _ ≫ T.map (S.inv.app (x.snd i)) := by
    rw [hr]
    simp only [E, F, S, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  have hw : left.hom ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) W)).hom.app x.fst ≫
      H.map (x.iso.hom i) ≫ F.inv.app (x.snd i) =
      y.iso.hom i ≫ U.map (right i).hom := congrFun δ.hom.w i
  have en : G.map (U.map (right i).hom) ≫ E.inv.app (L.obj (x.snd i)) =
      E.inv.app (y.snd i) ≫ T.map (K.map (right i).hom) := E.inv.naturality (right i).hom
  change G.map left.hom ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Bicategory.rightUnitor (h ≫ g) ≪≫ (Bicategory.leftUnitor (h ≫ g)).symm) W)).hom.app x.fst ≫
      G.map (H.map (x.iso.hom i)) ≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r W)).inv.app (x.snd i) =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm) W)).hom.app y.fst ≫
      G.map (y.iso.hom i) ≫ E.inv.app (y.snd i)) ≫
      T.map (K.map (right i).hom ≫ S.inv.app (x.snd i))
  rw [unit] at hw
  rw [unit, unit, paste]
  change left.hom ≫ 𝟙 (H.obj x.fst) ≫ H.map (x.iso.hom i) ≫ F.inv.app (x.snd i) =
    y.iso.hom i ≫ U.map (right i).hom at hw
  rw [Category.id_comp] at hw
  change G.map left.hom ≫ 𝟙 (G.obj (H.obj x.fst)) ≫ G.map (H.map (x.iso.hom i)) ≫
      𝟙 _ ≫ G.map (F.inv.app (x.snd i)) ≫ 𝟙 _ ≫ E.inv.app (L.obj (x.snd i)) ≫
      𝟙 _ ≫ T.map (S.inv.app (x.snd i)) =
    (𝟙 (G.obj y.fst) ≫ G.map (y.iso.hom i) ≫ E.inv.app (y.snd i)) ≫
      T.map (K.map (right i).hom ≫ S.inv.app (x.snd i))
  have gw := congrArg (fun t => G.map t) hw
  simp only [Category.id_comp, Functor.map_comp, Category.assoc] at gw ⊢
  rw [reassoc_of% gw, reassoc_of% en]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of indexed lifts along two successive atlas squares agrees, up
to isomorphism, with transport along the pasted atlas square. -/
@[blueprint "relative_cech_atlas_point_paste"]
theorem relativeCechAtlasPoint_paste
    {C : Type u} [Category.{v} C]
    {X Y Z A B D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {a : A ⟶ X} {b : B ⟶ Y} {d : D ⟶ Z}
    {g : Y ⟶ X} {h : Z ⟶ Y} {k : B ⟶ A} {l : D ⟶ B} {m : D ⟶ A}
    (e : k ≫ a ≅ b ≫ g) (f : l ≫ b ≅ d ≫ h)
    (r : m ≫ a ≅ d ≫ h ≫ g) (s : m ≅ l ≫ k)
    (hr : r = ((((whiskerRightIso s a ≪≫ (α_ l k a)) ≪≫
        whiskerLeftIso l e) ≪≫ (α_ l b g).symm) ≪≫ whiskerRightIso f g) ≪≫ (α_ d h g))
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u,v,w,z} I (𝟙 Z) d).obj W)
    (y : (relativeCechLevel.{u,v,w,z} I (𝟙 Y) b).obj W)
    (hy : Nonempty (y ≅ relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) f I W x)) :
    Nonempty (relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm) e I W y ≅
      relativeCechSquarePoint.{u,v,w,z} (Bicategory.rightUnitor (h ≫ g) ≪≫ (Bicategory.leftUnitor (h ≫ g)).symm) r I W x) := by
  obtain ⟨δ⟩ := hy
  obtain ⟨ε, -⟩ := relativeCechAtlasPoint_paste_fst e f r s hr I W x y δ
  exact ⟨ε⟩

end HodgeAtoms.Stack
