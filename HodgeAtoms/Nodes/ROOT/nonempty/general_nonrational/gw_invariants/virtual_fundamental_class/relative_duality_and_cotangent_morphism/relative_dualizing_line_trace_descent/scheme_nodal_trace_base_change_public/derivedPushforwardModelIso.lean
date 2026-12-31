module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.LerayLocallySmall
public import StacksFrontier.Homology.DerivedCategory.Bridge.Basic

public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace HodgeAtoms

/-- **The derived direct image read at the two models.** `Rf_*` at the standard model
followed by the shrinking comparison of the derived categories of modules is `Rf_*` at the
locally small model preceded by the shrinking comparison. -/
@[blueprint "HodgeAtoms.derivedPushforwardModelIso"]
noncomputable def derivedPushforwardModelIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    @Stacks.Duality.derivedPushforward X Y f
        (HasDerivedCategory.standard X.Modules) (HasDerivedCategory.standard Y.Modules) ⋙
        (Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y).functor ≅
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor ⋙
        @Stacks.Duality.derivedPushforward X Y f
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y) :=
  Stacks.AlgebraicGeometry.dualityDerivedPushforwardModelIso f

end HodgeAtoms

end
