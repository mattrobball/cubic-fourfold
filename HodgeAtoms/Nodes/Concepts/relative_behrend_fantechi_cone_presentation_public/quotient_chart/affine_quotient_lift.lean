module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.chart_terminal
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.quotient_universal_map

/-! # Affine points of the quotient lift to the bundle -/

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Every point of the quotient `[A₁/A₀]` over an affine scheme is isomorphic to the image of a
point of the total stack `V₁`. -/
theorem quotientPart_exists_lift_of_isAffine {S : Scheme.{0}} {X : StackOver S}
    {hX : IsDeligneMumford X.X} {r₁ : ℕ}
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁}
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
    (hq : qMap = (Q.bundleEq ▸ Q.quotient).left)
    (y : Q.ambient.X.toSchPseudofunctor.CoGrothendieck) [IsAffine y.base] :
    ∃ σ : V₁.total.toSchPseudofunctor.CoGrothendieck,
      Nonempty ((Pseudofunctor.CoGrothendieck.map qMap).obj σ ≅ y) := by
  subst hq
  let z := Q.quotientChartEquiv.functor.obj y
  let U : X.X.toSchPseudofunctor.CoGrothendieck := z.base
  have hU : U.base ≅ y.base :=
    (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).mapIso (Q.quotientHeQ.app y)
  have : IsAffine U.base := .of_isIso hU.hom
  obtain ⟨p⟩ := exists_module_torsor_section_of_isAffine M₀ U z.fiber.torsor (Over.mk (𝟙 U))
  obtain ⟨b, ⟨e₂⟩⟩ := exists_chart_iso_of_torsor_section _ _ _ _ Q.quotientChartMap
    ⟨Q.quotientTrivialization, Q.quotientRestriction⟩ U z.fiber p
  have := quotientPart_chartSections_isEquivalence Q
  let σ := Q.quotientChartSections.objPreimage ⟨U, b⟩
  let e₁ := Q.quotientChartSections.objObjPreimageIso ⟨U, b⟩
  exact ⟨σ, ⟨Q.quotientChartEquiv.functor.preimageIso
    (Q.quotientCommutation.app σ ≪≫
      (Pseudofunctor.CoGrothendieck.map Q.quotientChartMap).mapIso e₁ ≪≫
      (Pseudofunctor.CoGrothendieck.ι _ U).mapIso e₂)⟩⟩

end HodgeAtoms.Stack
