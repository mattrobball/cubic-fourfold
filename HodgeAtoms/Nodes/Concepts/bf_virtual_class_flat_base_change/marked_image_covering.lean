module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_covering
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.module_homology_comparison

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))
local notation "ab(" Z ")" => (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) : (mods(Z)) ⥤ Sheaf Jf(Z) AddCommGrpCat.{1})
local notation "cls(" Z ", " Y ", " hN ", " M ", " W ", " u ")" =>
  (∃ y, ∃ ρ : (Functor.obj M y).base ≅ W, picardPointClass _ hN (Functor.obj M y) =
    ((DerivedCategory.homologyFunctor (Sheaf Jf(Z) AddCommGrpCat.{1}) 1).obj ((ab(Z)).mapDerivedCategory.obj Y)).obj.map ρ.hom.op
      ((((ab(Z)).mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app (op W) u))

variable {k : Type} [Field k] {X : StackOver (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- The images of the classes of the points of a cone are stable under restriction. -/
theorem coneClass_image_restrict (Z : MarkedConeSlice X)
    [∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩)] {Y Y' : DerivedCategory (mods(Z))} (f : Y ⟶ Y')
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} Z.F.CoGrothendieck)ᵒᵖ) Cat}
    (hN : IsPicardStackOf ((ab(Z)).mapDerivedCategory.obj Y) Pic)
    {C : StackInGroupoids.{0}} (M : C.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (hM : Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget Z.F ⋙ Over.forget _ ≅
        Pseudofunctor.CoGrothendieck.forget C.toSchPseudofunctor))
    {W' W : AsSmall.{1} Z.F.CoGrothendieck} (g : W' ⟶ W) (n : ((hOne(Z)).obj Y').val.obj (op W))
    (h : ∃ u : ((hOne(Z)).obj Y).val.obj (op W), cls(Z, Y, hN, M, W, u) ∧ ((hOne(Z)).map f).val.app (op W) u = n) :
    ∃ u : ((hOne(Z)).obj Y).val.obj (op W'), cls(Z, Y, hN, M, W', u) ∧
      ((hOne(Z)).map f).val.app (op W') u = ((hOne(Z)).obj Y').val.presheaf.map g.op n := by
  obtain ⟨u, hu, rfl⟩ := h
  let u' : ((hOne(Z)).obj Y).val.obj (op W') := ((hOne(Z)).obj Y).val.presheaf.map g.op u
  refine ⟨u', ?_, PresheafOfModules.naturality_apply ((hOne(Z)).map f).val g.op u⟩
  obtain ⟨y, ρ, hy⟩ := pointClass_map _ hN M hM.some g _ hu
  exact ⟨y, ρ, hy.trans (congrArg _ (moduleHomologyComparison_restrict (ab(Z)) Y g u).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a composite of two maps of complexes, let `R` be the image under the first of the classes of the points of a
cone. A section is locally on points an image under the second of a section in `R` exactly when it is locally on the site
an image under the composite of the class of a point of the cone. -/
theorem markedImage_covering (Z : MarkedConeSlice X)
    [∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩)]
    {Y L Y' : DerivedCategory (mods(Z))} (f : Y ⟶ L) (f' : L ⟶ Y') (h : Y ⟶ Y') (hf : f ≫ f' = h)
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} Z.F.CoGrothendieck)ᵒᵖ) Cat}
    (hN : IsPicardStackOf ((ab(Z)).mapDerivedCategory.obj Y) Pic)
    {C : StackInGroupoids.{0}} (M : C.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (hM : Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget Z.F ⋙ Over.forget _ ≅
        Pseudofunctor.CoGrothendieck.forget C.toSchPseudofunctor))
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ((hOne(Z)).obj L).val.obj (op ((pt(Z)).obj x)) → Prop)
    (hR : ∀ x m, R x m ↔ ∃ y, ∃ (ρ : (M.obj y).base ≅ (pt(Z)).obj x)
        (u : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))),
      picardPointClass _ hN (M.obj y) =
        ((DerivedCategory.homologyFunctor (Sheaf Jf(Z) AddCommGrpCat.{1}) 1).obj
          ((ab(Z)).mapDerivedCategory.obj Y)).obj.map ρ.hom.op
          ((((ab(Z)).mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app (op ((pt(Z)).obj x)) u) ∧
      ((hOne(Z)).map f).val.app (op ((pt(Z)).obj x)) u = m)
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (s : ((hOne(Z)).obj Y').val.obj (op ((pt(Z)).obj x))) :
    markedLocally Z Y' (fun y n => ∃ l, R y l ∧ ((hOne(Z)).map f').val.app (op ((pt(Z)).obj y)) l = n) x s ↔
      ∃ U ∈ Jf(Z) ((pt(Z)).obj x), ∀ ⦃W : AsSmall.{1} Z.F.CoGrothendieck⦄ (g : W ⟶ (pt(Z)).obj x), U g →
        ∃ u : ((hOne(Z)).obj Y).val.obj (op W), cls(Z, Y, hN, M, W, u) ∧
          ((hOne(Z)).map h).val.app (op W) u = ((hOne(Z)).obj Y').val.presheaf.map g.op s := by
  subst hf
  have e : ∀ (W : AsSmall.{1} Z.F.CoGrothendieck) (u : ((hOne(Z)).obj Y).val.obj (op W)),
      ((hOne(Z)).map (f ≫ f')).val.app (op W) u =
        ((hOne(Z)).map f').val.app (op W) (((hOne(Z)).map f).val.app (op W) u) := fun W u => by
    rw [(hOne(Z)).map_comp]
    rfl
  refine markedLocally_iff_covering Z Y' _
    (fun W n => ∃ u : ((hOne(Z)).obj Y).val.obj (op W), cls(Z, Y, hN, M, W, u) ∧
      ((hOne(Z)).map (f ≫ f')).val.app (op W) u = n)
    (fun W' W g n hn => coneClass_image_restrict Z (f ≫ f') hN M hM g n hn) (fun y n => ?_) x s
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨c, ρ, u, h₁, rfl⟩ := (hR _ _).mp hl
    exact ⟨u, ⟨c, ρ, h₁⟩, e _ u⟩
  · rintro ⟨u, ⟨c, ρ, h₁⟩, rfl⟩
    exact ⟨_, (hR _ _).mpr ⟨c, ρ, u, h₁, rfl⟩, (e _ u).symm⟩

end HodgeAtoms.Stack
