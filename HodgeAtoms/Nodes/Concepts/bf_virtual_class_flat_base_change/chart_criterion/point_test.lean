module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.test_iso.api
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_point_sections
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism from the scheme of a flat chart test to a test of the embedding chart
lifts to an isomorphism over the chart point. Its underlying morphism is the given scheme
map, and its projection is the canonical arrow of the chart test. -/
theorem normalSheafChartTests_pointAt {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    {B : StackInGroupoids.{0}} {p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B}
    (c : RelativeConeEmbeddingChart p) {T : Scheme.{0}} (u : T ⟶ c.U) :
    let b := sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := b.obj c.point
    let hq : (AsSmall.down.obj q).base.left = c.U := c.point.fiber.2
    let x := b.obj (c.pointAt u)
    let hx : (AsSmall.down.obj x).base.left = T := (c.pointAt u).fiber.2
    ∀ (W : Over q) (g : (normalSheafChartTests F q hq).obj W ≅ Over.mk u),
      ∃ κ : W ≅ Over.mk (b.map (c.pointAtHom u)),
        g.hom.left = (AsSmall.down.map κ.hom.left).base.left ≫ eqToHom hx ∧
        κ.hom.left ≫ b.map (c.pointAtHom u) = W.hom := by
  intro b q hq x hx W g
  let : ∀ A : Over S, IsGroupoid (F.obj ⟨op A⟩) := fun A => hF (op A)
  obtain ⟨κ, hκ⟩ := normalSheafChartTests_lift_iso F site q hq W (b.map (c.pointAtHom u))
    hx u (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F (c.pointAtHom u)) g
  exact ⟨κ, hκ, Over.w κ.hom⟩

end HodgeAtoms.Stack
