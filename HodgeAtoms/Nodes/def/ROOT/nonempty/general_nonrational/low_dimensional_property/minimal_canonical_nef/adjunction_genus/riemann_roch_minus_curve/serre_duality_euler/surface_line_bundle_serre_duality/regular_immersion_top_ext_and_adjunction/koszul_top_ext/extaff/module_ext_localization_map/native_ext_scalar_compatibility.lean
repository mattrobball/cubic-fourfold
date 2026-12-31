module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

namespace CategoryTheory.Abelian.Ext

@[blueprint "def.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.native_ext_scalar_compatibility"]
theorem native_ext_scalar_compatibility
    (A : Type u) [CommRing A] (g : A)
    (M N : ModuleCat.{u} A) (r : ℕ) (a : A)
    (e : Ext
      ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj M)
      ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj N) r) :
    (algebraMap A (Localization (Submonoid.powers g)) a) • e = a • e := by
  let B := Localization (Submonoid.powers g)
  let Y := (ModuleCat.localizedModuleFunctor (Submonoid.powers g)).obj N
  let : Linear B (ModuleCat.{u} B) := ModuleCat.Algebra.instLinear
  have hB := smul_eq_comp_mk₀ (R := B) e (algebraMap A B a)
  let : Linear A (ModuleCat.{u} B) := ModuleCat.Algebra.instLinear
  have hA := smul_eq_comp_mk₀ (R := A) e a
  have hsmul : (algebraMap A B a) • (𝟙 Y) = a • (𝟙 Y) := by
    ext x
    rfl
  rw [hB, hA, hsmul]

end CategoryTheory.Abelian.Ext
