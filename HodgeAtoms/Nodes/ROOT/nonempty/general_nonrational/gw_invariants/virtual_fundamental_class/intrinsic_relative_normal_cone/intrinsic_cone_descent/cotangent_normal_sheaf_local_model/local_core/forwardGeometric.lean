module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (forget)
open scoped Bicategory

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardGeometricProjection {S U : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (q : AsSmall.{1} F.CoGrothendieck) (hq : (AsSmall.down.obj q).base.left = U)
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (G : (sliceExtension Q).CoGrothendieck ⥤ Over q)
    (e : sliceExtensionTotalComparison Q ⋙ forget Q ≅ G ⋙ normalSheafChartTests F q hq) :
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    ∃ z : G ⋙ Over.forget q ⋙ B ≅ forget (sliceExtension Q),
      (∀ x, z.hom.app x = (e.inv.app x).left ≫ eqToHom x.fiber.2) ∧
      ∀ x, z.inv.app x ≫ B.map (G.obj x).hom ≫ eqToHom hq = SliceExtension.g x.fiber := by
  intro B
  let z := Functor.isoWhiskerRight e.symm (Over.forget U) ≪≫ sliceExtensionTotalComparisonProjection Q
  refine ⟨z, fun _ => rfl, fun x => ?_⟩
  have h : (e.hom.app x).left ≫ B.map (G.obj x).hom ≫ eqToHom hq =
      x.fiber.1.base.hom := Over.w (e.hom.app x)
  change (eqToHom x.fiber.2.symm ≫ (e.hom.app x).left) ≫
    B.map (G.obj x).hom ≫ eqToHom hq = SliceExtension.g x.fiber
  rw [Category.assoc, h]
  erw [← eqToHom_comp_sliceExtension_g x.fiber, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
