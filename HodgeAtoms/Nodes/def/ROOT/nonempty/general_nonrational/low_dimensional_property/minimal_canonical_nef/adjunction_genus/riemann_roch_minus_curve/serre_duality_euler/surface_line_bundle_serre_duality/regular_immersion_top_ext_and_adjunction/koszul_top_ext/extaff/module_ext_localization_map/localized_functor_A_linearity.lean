module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.CategoryTheory.Linear.LinearFunctor

@[expose] public section

universe v u

open CategoryTheory
open scoped ModuleCat.Algebra

/-- Localization of modules at the powers of an element is linear over the original
commutative ring. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.localized_functor_A_linearity"]
theorem localized_functor_A_linearity (A : Type u) [CommRing A] [Small.{v} A] (g : A) :
    Functor.Linear A
      (ModuleCat.localizedModuleFunctor.{v} (Submonoid.powers g)) := by
  set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency false in
    constructor
    intro X Y f a
    dsimp only [ModuleCat.localizedModuleFunctor]
    apply ModuleCat.hom_ext
    ext x
    change (IsLocalizedModule.mapExtendScalars (Submonoid.powers g)
      (X.localizedModuleMkLinearMap (Submonoid.powers g))
      (Y.localizedModuleMkLinearMap (Submonoid.powers g))
      (Localization (Submonoid.powers g)) (a • f.hom)) x =
      algebraMap A (Localization (Submonoid.powers g)) a •
        ((IsLocalizedModule.mapExtendScalars (Submonoid.powers g)
          (X.localizedModuleMkLinearMap (Submonoid.powers g))
          (Y.localizedModuleMkLinearMap (Submonoid.powers g))
          (Localization (Submonoid.powers g)) f.hom) x)
    calc
      _ = a • ((IsLocalizedModule.mapExtendScalars (Submonoid.powers g)
        (X.localizedModuleMkLinearMap (Submonoid.powers g))
        (Y.localizedModuleMkLinearMap (Submonoid.powers g))
        (Localization (Submonoid.powers g)) f.hom) x) := by
          exact congrArg (fun h => h x)
            ((IsLocalizedModule.mapExtendScalars (Submonoid.powers g)
              (X.localizedModuleMkLinearMap (Submonoid.powers g))
              (Y.localizedModuleMkLinearMap (Submonoid.powers g))
              (Localization (Submonoid.powers g))).map_smul a f.hom)
      _ = algebraMap A (Localization (Submonoid.powers g)) a •
          ((IsLocalizedModule.mapExtendScalars (Submonoid.powers g)
            (X.localizedModuleMkLinearMap (Submonoid.powers g))
            (Y.localizedModuleMkLinearMap (Submonoid.powers g))
            (Localization (Submonoid.powers g)) f.hom) x) := by
          exact (algebraMap_smul (Localization (Submonoid.powers g)) a _).symm
