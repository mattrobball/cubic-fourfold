module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.fibre_values.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# The triangle identity for slice extensions of composite maps

For slice stacks `F, H, J, K` over `Over S` and strong transformations `i : F ⟶ H`,
`j : H ⟶ J`, `k : F ⟶ J`, `p : F ⟶ K`, `q : H ⟶ K`, `r : J ⟶ K`, invertible modifications
`e : map i ≫ map j ≅ map k`, `a : map i ≫ map q ≅ map p`, `b : map j ≫ map r ≅ map q`,
`d : map k ≫ map r ≅ map p` all lying over the base, and compatible with `e` at every object,
the induced modifications `ofSliceMapComp e`, `ofSliceMapComp d`, `ofSliceMapComp b`,
`ofSliceMapComp a` satisfy the triangle identity after whiskering with the extension of `r`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- On an object of the fibre over `T`, `StackOver.ofSliceMap` sends the object `a` to the image of
`a.1` under `CoGrothendieck.map`. -/
theorem StackOver.ofSliceMap_obj_val
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (T : Scheme.{u}) (a : (totalProj F).Fiber T) :
    (((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app ⟨op T⟩).toFunctor.obj a).1 =
      (Pseudofunctor.CoGrothendieck.map α).obj a.1 := by
  rw [StackOver.ofSliceMap_left hFG hHG hFS hHS α]
  change ((sliceMapFib α T).obj a).1 = _
  exact sliceMapFib_obj_val α T a

/-- On a morphism of the fibre over `T`, `StackOver.ofSliceMap` acts as `CoGrothendieck.map`. -/
theorem StackOver.ofSliceMap_map_val
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (T : Scheme.{u}) {A B : (totalProj F).Fiber T} (ψ : A ⟶ B) :
    HEq (((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app ⟨op T⟩).toFunctor.map ψ).1
      ((Pseudofunctor.CoGrothendieck.map α).map ψ.1) := by
  rw [StackOver.ofSliceMap_left hFG hHG hFS hHS α]
  exact sliceMapFib_map_val α T ψ


/-- On a morphism of the fibre over `T`, `StackOver.ofSliceMap` acts as `CoGrothendieck.map`
(up to the object identifications `StackOver.ofSliceMap_obj_val`). -/
theorem StackOver.ofSliceMap_map_val'
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (T : Scheme.{u}) {A B : (totalProj F).Fiber T} (ψ : A ⟶ B) :
    (((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app ⟨op T⟩).toFunctor.map ψ).1 =
      eqToHom (StackOver.ofSliceMap_obj_val hFG hHG hFS hHS α T A) ≫
        (Pseudofunctor.CoGrothendieck.map α).map ψ.1 ≫
        eqToHom (StackOver.ofSliceMap_obj_val hFG hHG hFS hHS α T B).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr (StackOver.ofSliceMap_map_val hFG hHG hFS hHS α T ψ)

theorem StackOver.ofSliceMapComp_hom_app
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base)
    (T : Scheme.{u}) (a : (totalProj F).Fiber T) :
    ((((StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice).hom.as.app
        ⟨op T⟩).toNatTrans.app a).1) =
      eqToHom (by simp only [StackOver.ofSliceMap_left]; rfl) ≫
        eSlice.hom.app a.1 ≫
      eqToHom (by simp only [StackOver.ofSliceMap_left]; rfl) := by
  have h := StackOver.ofSliceMapComp_hom_app_val hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice T a
  exact (conj_eqToHom_iff_heq' _ _ _ _).mpr h

variable {F H J K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem StackOver.ofSliceMapComp_triangle
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hJ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (J.obj ⟨U⟩))
    (hK : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hJs : J.IsStack (Scheme.fppfTopology.over S))
    (hKs : K.IsStack (Scheme.fppfTopology.over S))
    (i : F ⟶ H) (j : H ⟶ J) (k : F ⟶ J) (p : F ⟶ K) (q : H ⟶ K) (r : J ⟶ K)
    (e : Pseudofunctor.CoGrothendieck.map i ⋙ Pseudofunctor.CoGrothendieck.map j ≅
      Pseudofunctor.CoGrothendieck.map k)
    (he : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget J).map (e.hom.app x) = 𝟙 x.base)
    (a : Pseudofunctor.CoGrothendieck.map i ⋙ Pseudofunctor.CoGrothendieck.map q ≅
      Pseudofunctor.CoGrothendieck.map p)
    (ha : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (a.hom.app x) = 𝟙 x.base)
    (b : Pseudofunctor.CoGrothendieck.map j ⋙ Pseudofunctor.CoGrothendieck.map r ≅
      Pseudofunctor.CoGrothendieck.map q)
    (hb : ∀ x : H.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (b.hom.app x) = 𝟙 x.base)
    (d : Pseudofunctor.CoGrothendieck.map k ⋙ Pseudofunctor.CoGrothendieck.map r ≅
      Pseudofunctor.CoGrothendieck.map p)
    (hd : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (d.hom.app x) = 𝟙 x.base)
    (hcompat : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.map r).map (e.hom.app x) ≫ d.hom.app x =
        b.hom.app ((Pseudofunctor.CoGrothendieck.map i).obj x) ≫ a.hom.app x) :
    (StackOver.ofSliceMapComp hF hH hJ hFs hHs hJs i j k e he).hom ▷
        (StackOver.ofSliceMap hJ hK hJs hKs r).left ≫
        (StackOver.ofSliceMapComp hF hJ hK hFs hJs hKs k r p d hd).hom =
      (α_ (StackOver.ofSliceMap hF hH hFs hHs i).left
          (StackOver.ofSliceMap hH hJ hHs hJs j).left
          (StackOver.ofSliceMap hJ hK hJs hKs r).left).hom ≫
        (StackOver.ofSliceMap hF hH hFs hHs i).left ◁
          (StackOver.ofSliceMapComp hH hJ hK hHs hJs hKs j r q b hb).hom ≫
        (StackOver.ofSliceMapComp hF hH hK hFs hHs hKs i q p a ha).hom := by
  ext V x
  apply Functor.Fiber.hom_ext
  dsimp only [Functor.Fiber.fiberInclusion]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app]
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val]
  have hα : (α_ ((Over.Hom.left (ofSliceMap hF hH hFs hHs i)).app V)
      ((Over.Hom.left (ofSliceMap hH hJ hHs hJs j)).app V)
      ((Over.Hom.left (ofSliceMap hJ hK hJs hKs r)).app V)).hom.toNatTrans.app x = 𝟙 _ := rfl
  rw [hα]
  rw [SliceExtension.id_val]
  erw [Category.id_comp]
  rcases V with ⟨⟨T⟩⟩
  rw [StackOver.ofSliceMapComp_hom_app hF hJ hK hFs hJs hKs k r p d hd T x]
  rw [StackOver.ofSliceMapComp_hom_app hH hJ hK hHs hJs hKs j r q b hb T
    (((Over.Hom.left (ofSliceMap hF hH hFs hHs i)).app ⟨op T⟩).toFunctor.obj x)]
  rw [StackOver.ofSliceMapComp_hom_app hF hH hK hFs hHs hKs i q p a ha T x]
  rw [StackOver.ofSliceMap_map_val' hJ hK hJs hKs r T
    (((StackOver.ofSliceMapComp hF hH hJ hFs hHs hJs i j k e he).hom.as.app
      ⟨op T⟩).toNatTrans.app x)]
  rw [StackOver.ofSliceMapComp_hom_app hF hH hJ hFs hHs hJs i j k e he T x]
  rw [Functor.map_comp, Functor.map_comp]
  rw [eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  simp only [← Category.assoc, eqToHom_trans]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  erw [Category.id_comp]
  have hLi : ((((Over.Hom.left (ofSliceMap hF hH hFs hHs i)).app ⟨op T⟩).toFunctor.obj x).1) =
      (Pseudofunctor.CoGrothendieck.map i).obj ((x : (totalProj F).Fiber T).1) :=
    StackOver.ofSliceMap_obj_val hF hH hFs hHs i T x
  rw [hcompat ((x : (totalProj F).Fiber T).1)]
  cases hLi
  rfl



end HodgeAtoms.Stack
