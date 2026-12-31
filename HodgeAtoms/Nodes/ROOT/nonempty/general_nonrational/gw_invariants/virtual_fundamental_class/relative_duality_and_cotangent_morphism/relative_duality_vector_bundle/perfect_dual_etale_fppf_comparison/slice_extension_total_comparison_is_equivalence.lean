module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor

set_option linter.style.haveILetI false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v u w w'

variable {C : Type u} [Category.{v} C] {S : C}

-- Transport the library lift's codomain from the strict-fibre representative.
set_option quotPrecheck false in
local notation "cartesianLift[" P ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (P).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

set_option backward.isDefEq.respectTransparency false in
/-- The total comparison for the slice extension is an equivalence. -/
@[blueprint "slice_extension_total_comparison_is_equivalence"]
theorem sliceExtensionTotalComparison_isEquivalence
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) :
    (sliceExtensionTotalComparison F).IsEquivalence := by
  let c := sliceExtensionTotalComparison F
  have lift {A B : CoGrothendieck (sliceExtension F)} (f : A ⟶ B) :
      IsHomLift (totalProj F) f.base (c.map f) := by
    haveI hfiber : IsHomLift (totalProj F) (𝟙 A.base) f.fiber.1 := f.fiber.2
    exact IsHomLift.comp_lift_id_left (totalProj F) f.base
      cartesianLift[F, f.base, B.fiber] f.fiber.1
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro A B f g h
    have hbase (k : A ⟶ B) : k.base =
        eqToHom A.fiber.2.symm ≫ (totalProj F).map (c.map k) ≫ eqToHom B.fiber.2 :=
      letI := lift k
      IsHomLift.fac (totalProj F) k.base (c.map k)
    have hfg : f.base = g.base := (hbase f).trans (h ▸ (hbase g).symm)
    cases f with
    | mk fBase fFiber =>
      cases g with
      | mk gBase gFiber =>
        change fBase = gBase at hfg
        subst gBase
        have hFiber : fFiber = gFiber := by
          apply SliceExtension.ext_of_cart fBase cartesianLift[F, fBase, B.fiber]
          exact h
        cases hFiber
        rfl
  · intro A B k
    let f : A.base ⟶ B.base :=
      eqToHom A.fiber.2.symm ≫ (totalProj F).map k ≫ eqToHom B.fiber.2
    have hk : IsHomLift (totalProj F) f k :=
      IsHomLift.of_fac (totalProj F) f k A.fiber.2 B.fiber.2 rfl
    let cart : ((SliceExtension.pull f).obj B.fiber).1 ⟶ B.fiber.1 :=
      cartesianLift[F, f, B.fiber]
    have hcart : IsStronglyCartesian (totalProj F) f cart :=
      SliceExtension.cart_isStronglyCartesian f B.fiber
    have hc : IsCartesian (totalProj F) f cart :=
      @IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
        (totalProj F) _ _ _ _ f cart hcart
    obtain ⟨k', ⟨hk', hfac⟩, _⟩ := @hc.universal_property _ k hk
    exact ⟨⟨f, ⟨k', hk'⟩⟩, hfac⟩
  · intro A
    exact ⟨⟨(totalProj F).obj A, ⟨A, rfl⟩⟩, ⟨Iso.refl A⟩⟩

end HodgeAtoms.Stack
