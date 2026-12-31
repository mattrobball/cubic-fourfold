module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChangeArrow

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The arrow of flat slices given by a change of charts lies over the map of
chart schemes. -/
theorem chartForward_changeBase {S U V : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (u : (schemeStack U).toSchPseudofunctor ⟶ sliceExtension F)
    (v : (schemeStack V).toSchPseudofunctor ⟶ sliceExtension F) (h : V ⟶ U)
    (cell : v ≅ schemeStackMap h ≫ u)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let wu := (map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
    let wv := (map v).obj (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck)
    let r : wv ⟶ wu := (ι (sliceExtension F) V).map
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀
    (AsSmall.down.map (C.map r)).base.left ≫ eqToHom wu.fiber.2 = eqToHom wv.fiber.2 ≫ h := by
  intro C wu wv r
  refine ((sliceExtensionTotalComparisonProjection F).hom.naturality r).trans
    (congrArg (eqToHom wv.fiber.2 ≫ ·) ?_)
  change 𝟙 V ≫ b₀.base = h
  rw [Category.id_comp]
  exact (toUniversalPoint_base _ b₀).trans (Category.id_comp h)

end HodgeAtoms.Stack.CotangentLocal
