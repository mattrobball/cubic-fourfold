module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Order.Lattice.Nat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.cart_comp_isStronglyCartesian
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_hom_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Transport along a fibrewise equivalence of strong transformations: if `ρ : P ⟶ Q` is a
strong transformation whose components are equivalences and `β : P ⟶ R`, then composing
the quasi-inverse of `ρ` with `β` gives `αExt : Q ⟶ R` with `ρ ≫ αExt ≅ β` as strong
transformations, and hence an isomorphism of the induced functors on Grothendieck total
categories. -/
private theorem strongTransTransportOfIsEquivalence
    {B : Type u₂} [Category.{v₂} B]
    {P Q R : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{x, x'}}
    (ρ : P.StrongTrans Q)
    (hρ : ∀ (X : B), (ρ.app ⟨op X⟩).toFunctor.IsEquivalence)
    (β : P.StrongTrans R) :
    ∃ αExt : Q.StrongTrans R,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P) (G := R))
        (ρ.vcomp αExt) β) ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map (ρ.vcomp αExt) ≅
        Pseudofunctor.CoGrothendieck.map β) := by
  haveI : ∀ a : LocallyDiscrete Bᵒᵖ, (ρ.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨X⟩⟩ => hρ X
  let e := ρ.equivalenceOfIsEquivalence
  have mapIsoOfIso : ∀ {η θ : P.StrongTrans R}
      (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P) (G := R)) η θ),
      Pseudofunctor.CoGrothendieck.map η ≅ Pseudofunctor.CoGrothendieck.map θ :=
    fun {η θ} i => NatIso.ofComponents (fun A => totalModificationComponent i A)
      (fun {A B} φ => totalModificationComponent_naturality i φ)
  let αExt := e.inv.vcomp β
  have isoρσ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P) (G := R))
      (ρ.vcomp αExt) β :=
    (Pseudofunctor.StrongTrans.associator ρ e.inv β).symm ≪≫
      (Bicategory.whiskerRightIso e.unit β).symm ≪≫
      Pseudofunctor.StrongTrans.leftUnitor β
  exact ⟨αExt, ⟨isoρσ⟩, ⟨mapIsoOfIso isoρσ⟩⟩

set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

/-- Every strong transformation on a slice extends to the slice extensions. Transport through
the fibrewise equivalence `ρ` gives the extension from `H` only up to coherent isomorphism:
the composite of `ρ` with the extension is isomorphic to the directly induced
transformation as strong transformations (an invertible modification) of slice extensions, the total-category comparison square
commutes up to natural isomorphism, and β is strict on each summand as a functor:
including a summand and then applying β equals applying α in the summand and then
including it. Moreover the constructed β is base-change coherent on summands in the sense of
`SummandStrictBaseChange`, for every proof of the functor equality on summands. -/
@[blueprint "universal_family_extension_summand_strict"]
theorem universalFamilyExtensionSummandStrict
    {C : Type u₁} [Category.{v₁} C] {S : C}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (α : F.StrongTrans G)
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
    (ρ : (sliceExtension F).StrongTrans H)
    (hρ : ∀ (T : C), (ρ.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ (αExt : H.StrongTrans (sliceExtension G))
      (β : (sliceExtension F).StrongTrans (sliceExtension G)),
      (∀ (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
        ((β.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x)) =
          SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ∧
      (∀ (T : C) (g : T ⟶ S),
        ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
          (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g))) ∧
      (∀ (hFun : ∀ (T : C) (g : T ⟶ S),
          ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
            (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g))),
        SummandStrictBaseChange α β hFun) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension F)
          (G := sliceExtension G)) (ρ.vcomp αExt) β) ∧
      Nonempty
        ((sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α) ≅
          (Pseudofunctor.CoGrothendieck.map (ρ.vcomp αExt) ⋙
            sliceExtensionTotalComparison G)) := by
  obtain ⟨αExt, ⟨hiso⟩, ⟨hmapiso⟩⟩ :=
    strongTransTransportOfIsEquivalence ρ hρ (sliceExtensionMap α)
  have hβiso : (Pseudofunctor.CoGrothendieck.map (sliceExtensionMap α) ⋙
        sliceExtensionTotalComparison G) ≅
      (sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α) :=
    sliceMapE α
  have hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := F) T g) ⋙ ((sliceExtensionMap α).app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g)) :=
    fun T g => sliceMap_inclFibre_eq α T g
  refine ⟨αExt, sliceExtensionMap α, ?_, hFun,
    fun h => sliceMap_summandStrictBaseChange α h, ⟨hiso⟩, ⟨?_⟩⟩
  · intro T g x
    exact sliceMap_obj_mk α g x
  · exact hβiso.symm ≪≫ (Functor.isoWhiskerRight hmapiso (sliceExtensionTotalComparison G)).symm

/-- Every strong transformation on a slice extends to the slice extensions. Transport through
the fibrewise equivalence `ρ` gives the extension from `H` only up to coherent isomorphism:
the composite of `ρ` with the extension is isomorphic to the directly induced
transformation as strong transformations (an invertible modification) of slice extensions, and the total-category comparison square
commutes up to natural isomorphism. -/
@[blueprint "universal_family_extension_map_data"]
theorem universalFamilyExtensionMapData
    {C : Type u₁} [Category.{v₁} C] {S : C}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (α : F.StrongTrans G)
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
    (ρ : (sliceExtension F).StrongTrans H)
    (hρ : ∀ (T : C), (ρ.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ (αExt : H.StrongTrans (sliceExtension G))
      (β : (sliceExtension F).StrongTrans (sliceExtension G)),
      (∀ (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
        ((β.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x)) =
          SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension F)
          (G := sliceExtension G)) (ρ.vcomp αExt) β) ∧
      Nonempty
        ((sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α) ≅
          (Pseudofunctor.CoGrothendieck.map (ρ.vcomp αExt) ⋙
            sliceExtensionTotalComparison G)) := by
  obtain ⟨αExt, β, hobj, _hFun, _hBC, hmod, htotal⟩ :=
    universalFamilyExtensionSummandStrict F G α H ρ hρ
  exact ⟨αExt, β, hobj, hmod, htotal⟩

end HodgeAtoms.Stack
