module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

set_option backward.isDefEq.respectTransparency false

/-- An automorphism over the base of the total functor of a map into a slice extension, read in
the original total category, comes from an automorphism of the map. -/
@[blueprint "slice_extension_iso_of_total_automorphism"]
theorem exists_sliceExtension_iso_of_total {C : Type u₁} [Category.{v₁} C] {S : C}
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    (α : X ⟶ sliceExtension Z)
    (μ : Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z ≅
      Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z)
    (hμ : ∀ x, (μ.hom.app x).base = 𝟙 _) :
    ∃ τ : α ≅ α, ∀ (V : C) (x : X.obj ⟨op V⟩),
      ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x).1 = μ.hom.app ⟨V, x⟩ := by
  have := sliceExtensionTotalComparison_isEquivalence Z
  let ff := (Functor.FullyFaithful.ofFullyFaithful (sliceExtensionTotalComparison Z)).whiskeringRight
    X.CoGrothendieck
  let e : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map α :=
    ff.preimageIso μ
  have he : ∀ x, (sliceExtensionTotalComparison Z).map (e.hom.app x) = μ.hom.app x := fun x =>
    congrArg (fun t => t.app x) (ff.map_preimage μ.hom)
  have hbase : ∀ x, (e.hom.app x).base = 𝟙 x.base := by
    intro x
    have h : (totalProj Z).map ((sliceExtensionTotalComparison Z).map (e.hom.app x)) ≫
          (sliceExtensionTotalComparisonProjection Z).hom.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x) =
        (sliceExtensionTotalComparisonProjection Z).hom.app
            ((Pseudofunctor.CoGrothendieck.map α).obj x) ≫ (e.hom.app x).base :=
      (sliceExtensionTotalComparisonProjection Z).hom.naturality (e.hom.app x)
    rw [he x] at h
    have h1 : (totalProj Z).map (μ.hom.app x) = 𝟙 _ := by
      change (μ.hom.app x).base.left = 𝟙 _
      rw [hμ x]
      rfl
    rw [h1] at h
    exact (cancel_epi ((sliceExtensionTotalComparisonProjection Z).hom.app
      ((Pseudofunctor.CoGrothendieck.map α).obj x))).mp
        ((h.symm.trans (Category.id_comp _)).trans (Category.comp_id _).symm)
  obtain ⟨τ, hτ⟩ := exists_strongTransIso_of_total α α e hbase
  refine ⟨τ, fun V x => ?_⟩
  refine (sliceExtensionTotalComparison_map_vertical Z
    ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x)).symm.trans ?_
  exact (congrArg (sliceExtensionTotalComparison Z).map (hτ V x)).trans (he ⟨V, x⟩)

end HodgeAtoms.Stack
