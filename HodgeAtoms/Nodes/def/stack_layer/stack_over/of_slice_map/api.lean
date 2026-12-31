module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

/-- A fibrewise equivalence over the slice remains one after extension to all schemes. -/
theorem StackOver.ofSliceMap_isFiberwiseEquiv {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (hα : ∀ U : Over S, (α.app ⟨op U⟩).toFunctor.IsEquivalence) :
    (StackOver.ofSliceMap hFG hHG hFS hHS α).left.IsFiberwiseEquiv := by
  let M := Pseudofunctor.CoGrothendieck.map α
  have hf : ∀ a, (α.app a).toFunctor.Faithful := fun a => (hα a.as.unop).faithful
  have hfull : ∀ a, (α.app a).toFunctor.Full := fun a => (hα a.as.unop).full
  have : M.Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map α hf
  have : M.Full := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.full_map α hfull hf
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  intro T
  change (sliceMapFib α T).IsEquivalence
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y p q hpq
    apply SliceExtension.hom_ext
    exact M.map_injective (congrArg Subtype.val hpq)
  · intro x y p
    obtain ⟨q, hq⟩ := M.map_surjective (show M.obj x.1 ⟶ M.obj y.1 from p.1)
    have hp : (totalProj H).IsHomLift (𝟙 T) (M.map q) := by
      rw [hq]
      exact p.2
    have hq' : (totalProj F).IsHomLift (𝟙 T) q :=
      IsHomLift.of_fac (p := totalProj F) (𝟙 T) q x.2 y.2
        (IsHomLift.fac (totalProj H) (𝟙 T) (M.map q))
    exact ⟨⟨q, hq'⟩, SliceExtension.hom_ext hq⟩
  · intro y
    let g := SliceExtension.g y
    let η : H.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
    let I := inclFibre (F := H) T g
    have hy : I.obj η = y := SliceExtension.mk_eta y
    let P := (α.app ⟨op (Over.mk g)⟩).toFunctor
    have : P.IsEquivalence := hα (Over.mk g)
    exact ⟨(inclFibre (F := F) T g).obj (P.objPreimage η),
      ⟨I.mapIso (P.objObjPreimageIso η) ≪≫ eqToIso hy⟩⟩

/-- Canonical invertible modification comparing the composite of two `ofSliceMap` extensions
with the `ofSliceMap` extension of a third slice transformation, induced directly by a vertical
natural isomorphism on total categories (with no arbitrary choice). -/
noncomputable def StackOver.ofSliceMapComp {S : Scheme.{u}}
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
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base) :
    @CategoryTheory.Iso
      ((StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor) _
      (((StackOver.ofSliceMap hFG hHG hFS hHS α).left :
          (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
            (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor) ≫
        ((StackOver.ofSliceMap hHG hKG hHS hKS β).left :
          (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor ⟶
            (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor))
      ((StackOver.ofSliceMap hFG hKG hFS hKS δ).left :
        (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor) := by
  let compAt : ∀ (T : Scheme.{u}) (a : (totalProj F).Fiber T),
      (sliceMapFib β T).obj ((sliceMapFib α T).obj a) ⟶ (sliceMapFib δ T).obj a :=
    fun T a => ⟨eSlice.hom.app a.1, by
      obtain ⟨A, rfl⟩ := a
      refine IsHomLift.of_fac (p := totalProj K) _ _ rfl rfl ?_
      have h := congrArg (fun g => (Over.forget S).map g) (heSlice A)
      exact (h.trans ((Over.forget S).map_id A.base)).symm.trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  have hcomp_nat : ∀ (T : Scheme.{u}) {a b : (totalProj F).Fiber T} (φ : a ⟶ b),
      (sliceMapFib β T).map ((sliceMapFib α T).map φ) ≫ compAt T b =
        compAt T a ≫ (sliceMapFib δ T).map φ :=
    fun T {a b} φ => SliceExtension.hom_ext (eSlice.hom.naturality φ.1)
  refine Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents
      (fun a =>
        @asIso _ _ _ _ (compAt V.as.unop a)
          (have := sliceExtension_isGroupoid hKG V.as.unop
           IsGroupoid.all_isIso (C := (sliceExtension K).obj ⟨op V.as.unop⟩) _))
      (fun {a b} φ => hcomp_nat V.as.unop φ)))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext
      ext a
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app]
      let h := f.as.unop
      change compAt V'.as.unop ((SliceExtension.pull h).obj a) ≫
          sliceMapPsi δ h a =
        (𝟙 _ ≫ (sliceMapFib β V'.as.unop).map (sliceMapPsi α h a) ≫ 𝟙 _ ≫
          sliceMapPsi β h ((sliceMapFib α V.as.unop).obj a) ≫ 𝟙 _) ≫
        (SliceExtension.pull h).map (compAt V.as.unop a)
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      apply SliceExtension.ext_of_cart h
        (let f' : Over.mk (h ≫ SliceExtension.g ((sliceMapFib δ V.as.unop).obj a)) ⟶
            Over.mk (SliceExtension.g ((sliceMapFib δ V.as.unop).obj a)) := Over.homMk h rfl
         let x : K.obj ⟨op (Over.mk (SliceExtension.g ((sliceMapFib δ V.as.unop).obj a)))⟩ :=
           (SliceExtension.base_eq ((sliceMapFib δ V.as.unop).obj a)).symm ▸
             ((sliceMapFib δ V.as.unop).obj a).1.fiber
         let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f'
         (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u)
           (SliceExtension.mk_eta ((sliceMapFib δ V.as.unop).obj a)))
           (Pseudofunctor.CoGrothendieck.cartesianLift x f') :
             d ⟶ Subtype.val ((sliceMapFib δ V.as.unop).obj a)))
      erw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val]
      rw [Category.assoc, Category.assoc, Category.assoc,
        sliceMapPsi_fac δ h a, SliceExtension.pullMap_fac,
        ← Category.assoc (sliceMapPsi β h ((sliceMapFib α V.as.unop).obj a)).1,
        sliceMapPsi_fac β h ((sliceMapFib α V.as.unop).obj a)]
      erw [← Category.assoc]
      change eSlice.hom.app ((SliceExtension.pull h).obj a).1 ≫
          (Pseudofunctor.CoGrothendieck.map δ).map _ =
        ((Pseudofunctor.CoGrothendieck.map β).map (sliceMapPsi α h a).1 ≫
          (Pseudofunctor.CoGrothendieck.map β).map _) ≫ eSlice.hom.app a.1
      erw [← Functor.map_comp, sliceMapPsi_fac α h a]
      exact (eSlice.hom.naturality _).symm)

/-- The component of an extended slice map at a scheme sends a strict slice object
`mk g y` to `mk g (α y)`. -/
theorem StackOver.ofSliceMap_app_mk {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) {W : Scheme.{u}} (g : W ⟶ S) (y : F.obj ⟨op (Over.mk g)⟩) :
    ((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app ⟨op W⟩).toFunctor.obj
        (SliceExtension.mk g y) =
      SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj y) := by
  change (sliceMapFib α W).obj (SliceExtension.mk g y) = _
  exact sliceMap_obj_mk α g y

end HodgeAtoms.Stack
