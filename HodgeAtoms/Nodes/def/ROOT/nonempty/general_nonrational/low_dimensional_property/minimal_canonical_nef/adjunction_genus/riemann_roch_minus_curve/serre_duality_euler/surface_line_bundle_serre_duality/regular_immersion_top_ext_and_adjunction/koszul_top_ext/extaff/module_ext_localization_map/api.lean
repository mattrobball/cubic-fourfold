module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map

import all HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map

public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Bijectivity of the localized Ext comparison is exactly the statement that the
native Ext map localizes the source at the powers of `g`. -/
@[blueprint "module_ext_localization_map_bijective_iff"]
theorem module_ext_localization_map_bijective_iff
    (A : Type u) [CommRing A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (r : ℕ) :
    Function.Bijective (module_ext_localization_map A g M N r) ↔
      IsLocalizedModule (Submonoid.powers g)
        (letI : Functor.Linear A
            (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g)) :=
          localized_functor_A_linearity.{u, u} A g
        (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g)).mapExtLinearMap A
          (ModuleCat.of A M) (ModuleCat.of A N) r) := by
  let S := Submonoid.powers g
  let F := ModuleCat.localizedModuleFunctor.{u} S
  let : F.Linear A := localized_functor_A_linearity.{u, u} A g
  let X : ModuleCat.{u} A := ModuleCat.of A M
  let Y : ModuleCat.{u} A := ModuleCat.of A N
  let E := Abelian.Ext (F.obj X) (F.obj Y) r
  let src := Abelian.Ext X Y r
  let mk := (ModuleCat.of A src).localizedModuleMkLinearMap S
  have : IsLocalizedModule S mk :=
    ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of A src) S
  have : IsScalarTower A (Localization S) E :=
    IsScalarTower.of_algebraMap_smul
      (Abelian.Ext.native_ext_scalar_compatibility A g X Y r)
  have : IsLocalizedModule S (LinearMap.id : E →ₗ[A] E) :=
    isLocalizedModule_id S E (Localization S)
  let h := F.mapExtLinearMap A X Y r
  let φ := IsLocalizedModule.map S mk (LinearMap.id : E →ₗ[A] E) h
  have hφ : module_ext_localization_map A g M N r = φ := by
    rfl
  have hcomp : φ ∘ₗ mk = h := by
    simpa using (IsLocalizedModule.map_comp S mk (LinearMap.id : E →ₗ[A] E) h)
  suffices Function.Bijective φ ↔ IsLocalizedModule S h by
    simpa [hφ] using this
  refine ⟨?_, ?_⟩
  · intro hbij
    rw [← hcomp]
    exact (IsLocalizedModule.comp_iff_of_bijective_left S (f := mk) φ hbij).mpr inferInstance
  · intro hloc
    let e := IsLocalizedModule.linearEquiv S mk h
    have hagree : φ ∘ₗ mk = e.toLinearMap ∘ₗ mk := by
      ext x
      have hφx : φ (mk x) = h x := by
        simpa using congrArg (fun f => f x) hcomp
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hφx]
      exact (IsLocalizedModule.linearEquiv_apply S mk h x).symm
    have hEq : φ = e.toLinearMap :=
      IsLocalizedModule.ext S mk
        (IsLocalizedModule.map_units (f := (LinearMap.id : E →ₗ[A] E))) hagree
    rw [hEq]
    exact e.bijective
