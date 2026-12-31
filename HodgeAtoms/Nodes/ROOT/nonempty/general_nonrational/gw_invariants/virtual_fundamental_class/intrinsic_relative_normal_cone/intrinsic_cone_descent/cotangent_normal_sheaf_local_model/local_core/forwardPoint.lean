module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardPointBase {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let e := cotangentBigFlatSiteEquivalence F
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    ∃ (θ : b ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (sliceExtension F))
      (j : b ≅ C), ∀ x, B.map (j.inv.app x) ≫ θ.hom.app x = eqToHom x.fiber.2 := by
  intro e C b B
  let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
  let θ : b ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (sliceExtension F) :=
    Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
  refine ⟨θ, j, fun x => ?_⟩
  change B.map (j.inv.app x) ≫ B.map (j.hom.app x) ≫ eqToHom x.fiber.2 = _
  rw [← B.map_comp_assoc, j.inv_hom_id_app, B.map_id, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
