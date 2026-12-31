module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_pullback

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- Pushing a sieve forward along the chart-to-base composite commutes with pullback
along chart arrows. Step of `big_flat_small_chart_continuous`. -/
@[blueprint "big_flat_small_chart_scheme_pullback_pushforward"]
theorem bigFlatSmallChartSchemePullbackPushforward
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    ∀ {X A : SchemeCharts(sliceExtension F)} (T : Sieve X) (f : A ⟶ X),
      (T.pullback f).functorPushforward
          (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F) =
        (T.functorPushforward
          (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F)).pullback
          ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map f) := by
  intro X A T f
  apply le_antisymm
  · rintro _ q ⟨W, b', c, hb', rfl⟩
    refine ⟨W, b' ≫ f, c, hb', ?_⟩
    simp
  · rintro _ q ⟨B, g, k, hg, he⟩
    obtain ⟨C, p, r, hpf, hlift⟩ := bigFlatSmallChartPullback F f g
    obtain ⟨w, hw⟩ := hlift q k he
    refine ⟨C, p, w, ?_, hw.symm⟩
    change T (p ≫ f)
    rw [hpf]
    exact T.downward_closed hg r

end HodgeAtoms.Stack
