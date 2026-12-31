module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Localization.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_isomorphism
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.api

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace HodgeAtoms

universe u

/-- For a Noetherian ring `A`, element `g : A`, finitely generated `A`-module `P`, and
`A`-module `L`, the native `Ext` localization map gives an `A_g`-linear equivalence from
`LocalizedModule (Submonoid.powers g) (Ext^c_A(P, L))` to `Ext^c_{A_g}(P_g, L_g)` sending
`x / 1` to `Ext.mapExactFunctor F x`, and exhibits the codomain as the localization of the
domain along `Ext.mapExactFunctor F`. -/
@[blueprint "weakly_regular_top_ext_ext_loc"]
theorem weaklyRegularTopExtExtLoc
    {A : Type u} [CommRing A] [IsNoetherianRing A] (g : A) (c : ℕ)
    (P L : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [AddCommGroup L] [Module A L] :
    let S := Submonoid.powers g
    let Ag := Localization S
    let F := ModuleCat.localizedModuleFunctor.{u} S
    let Esrc := Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c
    let Etgt := Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c
    letI : Module A Etgt := Module.compHom Etgt (algebraMap A Ag)
    ∃ (eExt : LocalizedModule S Esrc ≃ₗ[Ag] Etgt)
      (extMap : Esrc →ₗ[A] Etgt),
      IsLocalizedModule S extMap ∧
      (∀ x, extMap x = Abelian.Ext.mapExactFunctor F x) ∧
      (∀ x, eExt (LocalizedModule.mk x (1 : S)) = Abelian.Ext.mapExactFunctor F x) := by
  let S := Submonoid.powers g
  let Ag := Localization S
  let F := ModuleCat.localizedModuleFunctor.{u} S
  let X := ModuleCat.of A P
  let Y := ModuleCat.of A L
  let Esrc := Abelian.Ext X Y c
  let Etgt := Abelian.Ext (F.obj X) (F.obj Y) c
  have hbij := module_ext_localization_isomorphism A g P L c
  have hloc := (module_ext_localization_map_bijective_iff A g P L c).mp hbij
  let : F.Linear A := localized_functor_A_linearity.{u, u} A g
  let h : Esrc →ₗ[A] Etgt := F.mapExtLinearMap A X Y c
  have : IsLocalizedModule S h := hloc
  have hscalar : ∀ (a : A) (y : Etgt), a • y = algebraMap A Ag a • y :=
    fun a y => (Abelian.Ext.native_ext_scalar_compatibility A g X Y c a y).symm
  have : IsScalarTower A Ag Etgt := IsScalarTower.of_algebraMap_smul (fun a y => (hscalar a y).symm)
  let mk : Esrc →ₗ[A] LocalizedModule S Esrc := LocalizedModule.mkLinearMap S Esrc
  let eExt : LocalizedModule S Esrc ≃ₗ[Ag] Etgt :=
    (IsLocalizedModule.linearEquiv S mk h).extendScalarsOfIsLocalization S Ag
  have heExt_mk (x : Esrc) : eExt (LocalizedModule.mk x (1 : S)) = Abelian.Ext.mapExactFunctor F x := by
    change IsLocalizedModule.linearEquiv S mk h (mk x) = _
    rw [IsLocalizedModule.linearEquiv_apply]
    rfl
  let : Module A Etgt := Module.compHom Etgt (algebraMap A Ag)
  have : IsScalarTower A Ag Etgt := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let extMap : Esrc →ₗ[A] Etgt :=
    { toFun := fun x => Abelian.Ext.mapExactFunctor F x
      map_add' := h.map_add
      map_smul' := fun a x => by
        change h (a • x) = algebraMap A Ag a • h x
        rw [h.map_smul, hscalar] }
  have hextLoc : IsLocalizedModule S extMap :=
    { map_units := fun s => by
        have : IsLocalizedModule S (LinearMap.id : Etgt →ₗ[A] Etgt) := isLocalizedModule_id S Etgt Ag
        exact IsLocalizedModule.map_units (f := (LinearMap.id : Etgt →ₗ[A] Etgt)) s
      surj := fun y => by
        obtain ⟨⟨x, s⟩, hxs⟩ := hloc.surj y
        refine ⟨⟨x, s⟩, ?_⟩
        change algebraMap A Ag s • y = h x
        rw [← hscalar]
        exact hxs
      exists_of_eq := fun {x₁ x₂} hEq => hloc.exists_of_eq hEq }
  exact ⟨eExt, extMap, hextLoc, fun _ => rfl, heExt_mk⟩

end HodgeAtoms
