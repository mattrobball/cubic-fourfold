module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.image_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.image_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_fibre_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_cone_smooth_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The local cone has the same saturated image along any two chart lifts. -/
@[blueprint "HodgeAtoms.Stack.coneImageEq_of_transitions"]
theorem coneImageEq_of_transitions
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX)
    (loc : RelativeConeLocalInclusions model) (ht : model.HasChartTransitions)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) w) :
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (loc.j b₀.chart).φ
      (coneNormalOver model.projection b₀)) =
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (loc.j b₁.chart).φ
      (coneNormalOver model.projection b₁)) := by
  refine coneImageEq_of_chartChange model.projection loc.Q (fun c => (loc.j c).φ)
    loc.jClosedImmersion ?_ b₀ b₁
  intro U u b c k h ha
  obtain ⟨_, trans⟩ := ht.transition
  obtain ⟨_, g, _, _, ⟨atlas⟩, _, _, _, ⟨sq⟩⟩ := trans k
  let l : RelativeConeChartLift (p := p) b.chart.toSource :=
    ⟨c.chart, k.ambient.chartMap, k.ambient.chartEtale, k.sourceCell.symm⟩
  have := b.chart.isClosedImmersion
  have := c.chart.isClosedImmersion
  have := k.ambient.chartEtale
  have := k.ambient.ambientSmooth
  obtain ⟨hm, α, hsm, hsur, hsq⟩ := normalConeSmooth_atlasSquare k.ambient.commutingSquare
  have hh := loc.image_eq_of_smooth_atlas_transition b.chart l g sq _ hm atlas α hsm hsur hsq
  rw [← saturatedImage_twoFiberProduct_snd, ← saturatedImage_twoFiberProduct_snd, hh]
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T z
  apply propext
  obtain ⟨e⟩ := coneNormalOver_chartChange_obj model.projection b c k h ha T z
  have : (saturatedImage (loc.j c.chart).φ).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  exact ((saturatedImage (loc.j c.chart).φ).prop T).prop_iff_of_iso e

/-- Chart inclusions with the agreement and refinement used for closed descent. -/
@[blueprint "HodgeAtoms.Stack.localConeClosedSubstackImages"]
theorem localConeClosedSubstackImages
    {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {S : StackOver Base} {p : StackInGroupoids.Hom X S.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (hS : IsAlgebraicStack S.X) (a : SmoothAtlas S.X.toSchPseudofunctor)
    (model : CotangentNormalSheafCharts p pX)
    (hAtlas : model.targetAtlas = a)
    (hScalar : ∀ c, model.HasScalarPresentation c) (ht : model.HasChartTransitions) :
    ∃ loc : RelativeConeLocalInclusions model,
      (∀ c, loc.chartQ c = chosenRelativeConeChartQuotient hS a c) ∧
      (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (loc.j b.chart).φ
          (coneNormalOver model.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (loc.j c.chart).φ
          (coneNormalOver model.projection c))) ∧
      (∀ {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (r : W' ⟶ W) (hr : Etale r) (b : RelativeConeChartLift (p := p) w),
        coneRefinementData model.projection loc.Q (fun c => (loc.j c).φ) b r hr) := by
  subst a
  obtain ⟨loc, he⟩ := localConeClosedSubstackChartData (S := S) model hScalar
  exact ⟨loc, he, fun b c => coneImageEq_of_transitions model loc ht b c,
    fun r hr b => coneRefinementData_of_pasting model.projection loc.Q
      (fun c => (loc.j c).φ) b r hr⟩

end HodgeAtoms.Stack
