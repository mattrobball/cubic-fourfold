module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory Opposite CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

universe u v w z
set_option backward.isDefEq.respectTransparency false

/-- Lift a fully faithful total functor to a slice extension, retaining the
comparison isomorphism and its compatibility with the test objects. -/
theorem sliceExtensionStrongOfTotal {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v z}}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hG : ∀ U : Cᵒᵖ, IsGroupoid ((sliceExtension G).obj ⟨U⟩))
    (W : F.CoGrothendieck ⥤ G.CoGrothendieck) [W.Full] [W.Faithful]
    (p : W ⋙ totalProj G ≅ CoGrothendieck.forget F) :
    ∃ α : F ⟶ sliceExtension G,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
      ∃ e : CoGrothendieck.map α ⋙ sliceExtensionTotalComparison G ≅ W,
        ∀ x, (totalProj G).map (e.hom.app x) ≫ p.hom.app x =
          (sliceExtensionTotalComparisonProjection G).hom.app ((CoGrothendieck.map α).obj x) := by
  let := sliceExtensionTotalComparison_isEquivalence G
  let L := sliceExtensionTotalComparison G
  let q := sliceExtensionTotalComparisonProjection G
  let D := W ⋙ L.inv
  let r : D ⋙ L ≅ W := Functor.associator _ _ _ ≪≫
    isoWhiskerLeft W L.asEquivalence.counitIso ≪≫ W.rightUnitor
  let t : D ⋙ CoGrothendieck.forget (sliceExtension G) ≅ CoGrothendieck.forget F :=
    isoWhiskerLeft D q.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight r (totalProj G) ≪≫ p
  obtain ⟨α, a, ha⟩ := strongTrans_of_fibredFunctor hG D t
  let := Functor.Full.of_iso a.symm
  let := Functor.Faithful.of_iso a.symm
  refine ⟨α, fibreFullFaithfulOfTotal α, isoWhiskerRight a L ≪≫ r, ?_⟩
  intro x
  change (totalProj G).map (L.map (a.hom.app x) ≫ r.hom.app x) ≫ _ = q.hom.app _
  rw [Functor.map_comp, Category.assoc]
  have h := ha x
  change (CoGrothendieck.forget (sliceExtension G)).map (a.hom.app x) ≫
    q.inv.app (D.obj x) ≫ 𝟙 _ ≫ (totalProj G).map (r.hom.app x) ≫ p.hom.app x = _ at h
  rw [Category.id_comp, ← Category.assoc, q.inv.naturality, Category.assoc] at h
  exact (Iso.inv_comp_eq (q.app _)).mp h |>.trans (Category.comp_id _)

end HodgeAtoms.Stack
