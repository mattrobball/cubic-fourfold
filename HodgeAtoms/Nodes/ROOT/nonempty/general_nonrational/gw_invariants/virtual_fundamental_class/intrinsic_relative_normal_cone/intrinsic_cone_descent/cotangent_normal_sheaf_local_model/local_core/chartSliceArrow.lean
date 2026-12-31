module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChangeBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- The object of the big flat site given by a scheme over the stack. -/
set_option quotPrecheck false in
local notation "slicePoint(" F ", " u ", " U ")" =>
  ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The arrow of slices determined by a change of charts may be read in the stack attached
to a stack on a slice or in its extension. -/
theorem chartForward_arrow_ofSlice {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v) ≅ schemeStackMap h ≫ u)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))
    {D : Type*} [Category* D] (C : (sliceExtension F).CoGrothendieck ⥤ D) :
    let wu := slicePoint(F, u, U)
    let wv := slicePoint(F, v, V)
    let r : wv ⟶ wu := (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀
    let r' : wv ⟶ wu := (Pseudofunctor.CoGrothendieck.ι
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor V).map
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀
    C.map r = C.map r' := rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The arrow between the slices of two charts determined by a change of charts. -/
def chartSliceArrow {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v) ≅ schemeStackMap h ≫ u)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj slicePoint(F, v, V) ⟶
      (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj slicePoint(F, u, U) :=
  let r : slicePoint(F, v, V) ⟶ slicePoint(F, u, U) :=
    (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀
  (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).map r

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The arrow of slices lies over the map of chart schemes. -/
theorem chartSliceArrow_base {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v) ≅ schemeStackMap h ≫ u)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :
    (AsSmall.down.map (chartSliceArrow F hF hStk u v h cell b₀)).base.left ≫
        eqToHom slicePoint(F, u, U).fiber.2 =
      eqToHom slicePoint(F, v, V).fiber.2 ≫ h :=
  chartForward_changeBase F u v h cell b₀

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The arrow of slices, read in the stack attached to a stack on a slice. -/
theorem chartSliceArrow_eq {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v) ≅ schemeStackMap h ≫ u)
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let wu := slicePoint(F, u, U)
    let wv := slicePoint(F, v, V)
    let r' : wv ⟶ wu := (Pseudofunctor.CoGrothendieck.ι
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor V).map
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app ⟨⟨𝟙 V⟩⟩) ≫ (map u).map b₀
    chartSliceArrow F hF hStk u v h cell b₀ = C.map r' :=
  chartForward_arrow_ofSlice F hF hStk u v h cell b₀
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})

end HodgeAtoms.Stack.CotangentLocal
