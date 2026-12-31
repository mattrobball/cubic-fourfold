module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

/-!
# Two-cells of maps into a slice extension from a faithful functor

An isomorphism between the total functors of two maps into a slice extension, given after a
faithful functor `I`, comes from an isomorphism of the maps as soon as each of its components is
the image under `I` of an arrow over the identity.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C}
  {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}

/-- An isomorphism over the base between the total functors of two maps into a slice extension,
read in the original total category, comes from an isomorphism of the maps. -/
theorem exists_strongTransIso_of_totalComparison (α β : X ⟶ sliceExtension Z)
    (μ : Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z ≅
      Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z)
    (hμ : ∀ x, (totalProj Z).IsHomLift (𝟙 x.base) (μ.hom.app x)) :
    ∃ τ : α ≅ β, ∀ (V : C) (x : X.obj ⟨op V⟩),
      ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x).1 = μ.hom.app ⟨V, x⟩ := by
  have := sliceExtensionTotalComparison_isEquivalence Z
  let ff := (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison Z)).whiskeringRight
    X.CoGrothendieck
  let e : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
    ff.preimageIso μ
  have he : ∀ x, (sliceExtensionTotalComparison Z).map (e.hom.app x) = μ.hom.app x := fun x =>
    congrArg (fun t => t.app x) (ff.map_preimage μ.hom)
  have hbase : ∀ x, (e.hom.app x).base = 𝟙 x.base := by
    intro x
    have h : (totalProj Z).map ((sliceExtensionTotalComparison Z).map (e.hom.app x)) ≫
          (sliceExtensionTotalComparisonProjection Z).hom.app
            ((Pseudofunctor.CoGrothendieck.map β).obj x) =
        (sliceExtensionTotalComparisonProjection Z).hom.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x) ≫ (e.hom.app x).base :=
      (sliceExtensionTotalComparisonProjection Z).hom.naturality (e.hom.app x)
    rw [he x] at h
    have h1 : (totalProj Z).map (μ.hom.app x) ≫
          eqToHom ((Pseudofunctor.CoGrothendieck.map β).obj x).fiber.2 =
        eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj x).fiber.2 ≫ 𝟙 x.base :=
      (@IsHomLift.commSq _ _ _ _ (totalProj Z) _ _ _ _ (𝟙 x.base) (μ.hom.app x) (hμ x)).w
    exact (cancel_epi ((sliceExtensionTotalComparisonProjection Z).hom.app
      ((Pseudofunctor.CoGrothendieck.map α).obj x))).mp (h.symm.trans h1)
  obtain ⟨τ, hτ⟩ := exists_strongTransIso_of_total α β e hbase
  refine ⟨τ, fun V x => ?_⟩
  refine (sliceExtensionTotalComparison_map_vertical Z
    ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x)).symm.trans ?_
  exact (congrArg (sliceExtensionTotalComparison Z).map (hτ V x)).trans (he ⟨V, x⟩)

/-- An isomorphism `θ` between the total functors of two maps into a slice extension, given after a
faithful functor `I`, comes from an isomorphism of the maps if the components of `θ` and of its
inverse are images of arrows, those of `θ` over the identity. -/
theorem exists_strongTransIso_of_faithful {E : Type*} [Category* E]
    (I : Pseudofunctor.CoGrothendieck Z ⥤ E) [I.Faithful] (α β : X ⟶ sliceExtension Z)
    (θ : (Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z) ⋙ I ≅
      (Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z) ⋙ I)
    (h : ∀ x, ∃ f : (Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z).obj x ⟶
        (Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).obj x,
      (totalProj Z).IsHomLift (𝟙 x.base) f ∧ I.map f = θ.hom.app x)
    (h' : ∀ x, ∃ f : (Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).obj x ⟶
        (Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z).obj x,
      I.map f = θ.inv.app x) :
    ∃ τ : α ≅ β, ∀ (V : C) (x : X.obj ⟨op V⟩),
      I.map ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x).1 = θ.hom.app ⟨V, x⟩ := by
  choose f hf hfI using h
  choose g hg using h'
  let μ : Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z ≅
      Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z :=
    NatIso.ofComponents (fun x =>
      { hom := f x
        inv := g x
        hom_inv_id := I.map_injective (by
          rw [I.map_comp, hfI, hg, I.map_id]
          exact θ.hom_inv_id_app x)
        inv_hom_id := I.map_injective (by
          rw [I.map_comp, hfI, hg, I.map_id]
          exact θ.inv_hom_id_app x) }) (fun {x y} k => I.map_injective
        ((I.map_comp _ _).trans (((congrArg (fun t => _ ≫ t) (hfI y)).trans
          (θ.hom.naturality k)).trans ((congrArg (fun t => t ≫ _) (hfI x)).symm.trans
            (I.map_comp _ _).symm))))
  obtain ⟨τ, hτ⟩ := exists_strongTransIso_of_totalComparison α β μ hf
  exact ⟨τ, fun V x => (congrArg I.map (hτ V x)).trans (hfI ⟨V, x⟩)⟩

end HodgeAtoms.Stack
