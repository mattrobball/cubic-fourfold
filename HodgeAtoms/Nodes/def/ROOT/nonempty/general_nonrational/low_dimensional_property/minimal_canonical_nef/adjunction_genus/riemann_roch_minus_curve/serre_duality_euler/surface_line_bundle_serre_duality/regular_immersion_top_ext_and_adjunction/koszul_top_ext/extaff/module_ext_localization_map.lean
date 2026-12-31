module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.localized_functor_A_linearity
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.native_ext_scalar_compatibility

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

/-- The native Ext comparison map extended along localization of its source. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map"]
noncomputable def module_ext_localization_map
    (A : Type u) [CommRing A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (r : ℕ) :
    ((ModuleCat.of A (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A N) r)).localizedModule
      (Submonoid.powers g)) →ₗ[A]
      Abelian.Ext
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj (ModuleCat.of A M))
        ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj (ModuleCat.of A N)) r := by
  let S := Submonoid.powers g
  let F := ModuleCat.localizedModuleFunctor S
  let E := Abelian.Ext (F.obj (ModuleCat.of A M)) (F.obj (ModuleCat.of A N)) r
  letI : F.Linear A := localized_functor_A_linearity A g
  letI : IsScalarTower A (Localization S) E :=
    IsScalarTower.of_algebraMap_smul
      (Abelian.Ext.native_ext_scalar_compatibility A g (ModuleCat.of A M) (ModuleCat.of A N) r)
  letI : IsLocalizedModule S (LinearMap.id : E →ₗ[A] E) :=
    isLocalizedModule_id S E (Localization S)
  letI := ModuleCat.localizedModule_isLocalizedModule
    (ModuleCat.of A (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A N) r)) S
  exact IsLocalizedModule.map S
    ((ModuleCat.of A (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A N) r)).localizedModuleMkLinearMap S)
    (LinearMap.id : E →ₗ[A] E)
    (F.mapExtLinearMap A (ModuleCat.of A M) (ModuleCat.of A N) r)
