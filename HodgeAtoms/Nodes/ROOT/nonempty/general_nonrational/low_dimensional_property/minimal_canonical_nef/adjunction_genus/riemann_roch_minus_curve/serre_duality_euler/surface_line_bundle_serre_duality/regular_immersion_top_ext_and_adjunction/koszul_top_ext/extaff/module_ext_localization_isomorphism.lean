module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map
public import Mathlib.RingTheory.Noetherian.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.finite_free_projective_resolution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_comparison_of_resolution

public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

/-- For every commutative ring `A`, element `g : A`, `A`-modules `M` and `N`, and `r : ℕ`,
if `A` is Noetherian and `M` is finitely generated over `A`, then (by localizing the
finite-free projective resolution of `M`) the localization comparison map
`module_ext_localization_map` is an isomorphism; its codomain is `Ext` over
`Localization (Submonoid.powers g)` of the localized images of `M` and `N`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_isomorphism"]
theorem module_ext_localization_isomorphism
    (A : Type u) [CommRing A] [IsNoetherianRing A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] (r : ℕ) :
    Function.Bijective (module_ext_localization_map A g M N r) := by
  classical
  obtain ⟨P, hP⟩ := finite_free_projective_resolution_exists A M
  exact module_ext_localization_comparison_of_resolution A g M N r P hP
