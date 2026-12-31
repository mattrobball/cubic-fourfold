module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack

public section

universe t

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A point of the target of a map of stacks isomorphic to the image of a point is isomorphic, over the identity of
the base, to this image in the total category. -/
theorem exists_total_iso_of_saturatedImage {C N : StackInGroupoids.{0}} (ι : StackInGroupoids.Hom C N)
    (n : N.toSchPseudofunctor.CoGrothendieck) (h : (saturatedImage ι).prop ⟨op n.base⟩ n.fiber) :
    ∃ y : C.toSchPseudofunctor.CoGrothendieck, Nonempty ((Pseudofunctor.CoGrothendieck.map ι).obj y ≅ n) := by
  obtain ⟨c, ⟨e⟩⟩ := (saturatedImage_prop_iff ι ⟨op n.base⟩ n.fiber).mp h
  let m : (Pseudofunctor.CoGrothendieck.map ι).obj ⟨n.base, c⟩ ⟶ n :=
    ⟨𝟙 n.base, e.hom ≫ (N.toSchPseudofunctor.mapId ⟨op n.base⟩).inv.toNatTrans.app n.fiber⟩
  have hm : IsIso m := totalCategory_isIso_of_isIso_base (fun T => N.isGroupoid T.unop) m
    (show IsIso (𝟙 n.base) from inferInstance)
  exact ⟨⟨n.base, c⟩, ⟨asIso m⟩⟩

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

include site hJ in
/-- Let `ι : C ⟶ N` be a closed immersion of stacks and let the total category of `N` map fully to that of the Picard
stack of `P`, over the underlying schemes. If the class of the image of a point `n` of `N` is a section `l` of the first
homology of `P`, then `l` is the class of a point of `C` exactly when `n` lies in the image of `ι`. -/
theorem coneClass_iff_mem (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat} (hN : IsPicardStackOf P Pic)
    {C N : StackInGroupoids.{0}} (ι : StackInGroupoids.Hom C N) (hι : IsClosedImmersion ι)
    (M : N.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor)
    (V : AsSmall.{1} F.CoGrothendieck)
    (l : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.obj (op V))
    (n : N.toSchPseudofunctor.CoGrothendieck) (σ : (M.obj n).base ≅ V)
    (hσ : picardPointClass P hN (M.obj n) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map σ.hom.op l) :
    (∃ y : C.toSchPseudofunctor.CoGrothendieck,
      ∃ ρ : (M.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)).base ≅ V,
        picardPointClass P hN (M.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op l) ↔
      (saturatedImage ι).prop ⟨op n.base⟩ n.fiber := by
  constructor
  · rintro ⟨y, ρ, hρ⟩
    obtain ⟨D, hD⟩ :=
      HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
        (A := C) (W := N) ι hι
    rw [← hD]
    refine D.prop_of_derivedPicardStackClass_eq site hJ P ((isPicardStackOf_iff P Pic).1 hN) M hM n
      ((Pseudofunctor.CoGrothendieck.map ι).obj y) (σ.hom ≫ ρ.inv) ?_ ?_
    · rw [← picardPointClass_eq P hN, ← picardPointClass_eq P hN, hσ, hρ,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Category.assoc, ρ.inv_hom_id, Category.comp_id]
    · rw [hD]
      exact saturatedImage_obj_mem ι ⟨op y.base⟩ y.fiber
  · intro h
    obtain ⟨y, ⟨e⟩⟩ := exists_total_iso_of_saturatedImage ι n h
    refine ⟨y, (Pseudofunctor.CoGrothendieck.forget Pic).mapIso (M.mapIso e) ≪≫ σ, ?_⟩
    rw [picardPointClass_of_hom P hN (M.map e.hom), hσ, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp]
    rfl

end HodgeAtoms.Stack
