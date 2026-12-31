module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import Mathlib.CategoryTheory.FiberedCategory.HasFibers

/-!
# The composite of two slice extensions is the extension of the composite

`sliceExtensionMap_comp_iso` compares `sliceExtensionMap a ≫ sliceExtensionMap b` with
`sliceExtensionMap (a ≫ b)` for strong transformations `a : F ⟶ H`, `b : H ⟶ K` between
slice-stacks, assuming only that the fibres of `K` are groupoids. Same construction as
`StackOver.ofSliceMapComp`, stated directly for `sliceExtensionMap`.
-/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

variable {S : Scheme.{u}}

/-- The cartesian lift morphism over `h : T' ⟶ T` at a fibre object `a`, out of the chosen
strong cartesian lift at `a.fiber`, adjusted to land in `Subtype.val a` by `mk_eta`. Same term
as in `of_slice_map.lean`, named so rewriting can treat it as one atom. -/
private noncomputable abbrev sliceCartLift {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T T' : Scheme.{u}} (h : T' ⟶ T) (a : (totalProj F).Fiber T) :
    Pseudofunctor.CoGrothendieck.domainCartesianLift
        ((SliceExtension.base_eq a).symm ▸ a.1.fiber)
        (Over.homMk (U := Over.mk (h ≫ SliceExtension.g a))
          (V := Over.mk (SliceExtension.g a)) h rfl) ⟶
      Subtype.val a :=
  let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
  let x : F.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
  let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
  Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
    (Pseudofunctor.CoGrothendieck.cartesianLift x f)

/-- The `sliceCartLift` form of `SliceExtension.pullMap_fac`, so rewriting keeps the lift as a
single atom instead of inline `let`s that defeat `rw`. -/
private theorem SliceExtension.pullMap_fac_atom {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T T' : Scheme.{u}} (h : T' ⟶ T) {a b : (totalProj F).Fiber T} (φ : a ⟶ b) :
    ((SliceExtension.pull h).map φ).1 ≫ sliceCartLift h b =
      sliceCartLift h a ≫ φ.1 :=
  SliceExtension.pullMap_fac h φ

/-- The underlying morphism of `sliceMapPsi α h a` composed with the canonical comparison
morphism for the target equals the image of the canonical comparison morphism for the source. -/
private theorem sliceMapPsi_fac {F₁ H₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (α : F₁ ⟶ H₁) {T' T : Scheme.{u}} (h : T' ⟶ T) (a : (totalProj F₁).Fiber T) :
    (sliceMapPsi α h a).1 ≫ sliceCartLift h ((sliceMapFib α T).obj a) =
      (Pseudofunctor.CoGrothendieck.map α).map (sliceCartLift h a) := by
  exact @HasFibers.inducedMap_comp Scheme.{u} H₁.CoGrothendieck _ _ (totalProj H₁)
    (HasFibers.canonical (totalProj H₁)) T' T
    ((sliceMapFib α T).obj a).1 ((sliceMapFib α T').obj ((SliceExtension.pull h).obj a))
    ((SliceExtension.pull h).obj ((sliceMapFib α T).obj a)) h
    (sliceCartLift (F := H₁) h ((sliceMapFib α T).obj a))
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H₁) h
      (sliceCartLift (F := H₁) h ((sliceMapFib α T).obj a)))
    ((Pseudofunctor.CoGrothendieck.map α).map (sliceCartLift (F := F₁) h a))
    (sliceMap_isHomLift α h (sliceCartLift (F := F₁) h a))

/-- The vertical morphism over `T` from the fibre of the composite of two slice extensions to the
fibre of the extension of the composite, given on objects by the symmetric inverse of
`CoGrothendieck.mapCompIso`. -/
noncomputable def sliceExtensionMap_comp_compAt
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (a : F ⟶ H) (b : H ⟶ K) (T : Scheme.{u}) (x : (totalProj F).Fiber T) :
    (sliceMapFib b T).obj ((sliceMapFib a T).obj x) ⟶ (sliceMapFib (a ≫ b) T).obj x :=
  ⟨(Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.app x.1, by
    obtain ⟨A, rfl⟩ := x
    refine IsHomLift.of_fac (p := totalProj K) _ _ rfl rfl ?_
    have heSlice : ∀ y : F.CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.forget K).map
          ((Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.app y) = 𝟙 y.base :=
      fun y => rfl
    have h := congrArg (fun g => (Over.forget S).map g) (heSlice A)
    exact (h.trans ((Over.forget S).map_id A.base)).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The vertical comparison `sliceExtensionMap_comp_compAt a b T` is natural in fibre objects. -/
theorem sliceExtensionMap_comp_compAt_naturality
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (a : F ⟶ H) (b : H ⟶ K) (T : Scheme.{u})
    {x y : (totalProj F).Fiber T} (φ : x ⟶ y) :
    (sliceMapFib b T).map ((sliceMapFib a T).map φ) ≫ sliceExtensionMap_comp_compAt a b T y =
      sliceExtensionMap_comp_compAt a b T x ≫ (sliceMapFib (a ≫ b) T).map φ := by
  apply SliceExtension.hom_ext
  exact ((Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.naturality φ.1)

/-- The slice extension of a composite slice transformation is the composite of the slice
extensions. Same construction as `StackOver.ofSliceMapComp`, but stated directly for
`sliceExtensionMap` and requiring only the groupoid property on the fibres of the target. -/
noncomputable def sliceExtensionMap_comp_iso
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (a : F ⟶ H) (b : H ⟶ K) :
    sliceExtensionMap a ≫ sliceExtensionMap b ≅ sliceExtensionMap (a ≫ b) := by
  have hcomp_nat : ∀ (T : Scheme.{u}) {x y : (totalProj F).Fiber T} (φ : x ⟶ y),
      (sliceMapFib b T).map ((sliceMapFib a T).map φ) ≫ sliceExtensionMap_comp_compAt a b T y =
        sliceExtensionMap_comp_compAt a b T x ≫ (sliceMapFib (a ≫ b) T).map φ :=
    fun T {x y} φ => sliceExtensionMap_comp_compAt_naturality a b T φ
  refine Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        @asIso _ _ _ _ (sliceExtensionMap_comp_compAt a b V.as.unop x)
          (have := sliceExtension_isGroupoid hKG V.as.unop
           IsGroupoid.all_isIso (C := (sliceExtension K).obj ⟨op V.as.unop⟩) _))
      (fun {x y} φ => hcomp_nat V.as.unop φ)))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext
      ext x
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app]
      let h := f.as.unop
      change sliceExtensionMap_comp_compAt a b V'.as.unop ((SliceExtension.pull h).obj x) ≫
          sliceMapPsi (a ≫ b) h x =
        (𝟙 _ ≫ (sliceMapFib b V'.as.unop).map (sliceMapPsi a h x) ≫ 𝟙 _ ≫
          sliceMapPsi b h ((sliceMapFib a V.as.unop).obj x) ≫ 𝟙 _) ≫
        (SliceExtension.pull h).map (sliceExtensionMap_comp_compAt a b V.as.unop x)
      rw [Category.id_comp, Category.comp_id, Category.id_comp]
      apply SliceExtension.ext_of_cart h (sliceCartLift h ((sliceMapFib (a ≫ b) V.as.unop).obj x))
      erw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val]
      erw [Category.assoc, Category.assoc, Category.assoc]
      rw [sliceMapPsi_fac (a ≫ b) h x]
      rw [SliceExtension.pullMap_fac_atom h (sliceExtensionMap_comp_compAt a b V.as.unop x)]
      rw [← Category.assoc ((sliceMapPsi b h ((sliceMapFib a V.as.unop).obj x)).1)]
      rw [sliceMapPsi_fac b h ((sliceMapFib a V.as.unop).obj x)]
      erw [← Category.assoc]
      change (Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.app
          ((SliceExtension.pull h).obj x).1 ≫
          (Pseudofunctor.CoGrothendieck.map (a ≫ b)).map _ =
        ((Pseudofunctor.CoGrothendieck.map b).map (sliceMapPsi a h x).1 ≫
          (Pseudofunctor.CoGrothendieck.map b).map _) ≫
          (Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.app x.1
      erw [← Functor.map_comp, sliceMapPsi_fac a h x]
      exact ((Pseudofunctor.CoGrothendieck.mapCompIso a b).symm.hom.naturality _).symm)

end HodgeAtoms.Stack
