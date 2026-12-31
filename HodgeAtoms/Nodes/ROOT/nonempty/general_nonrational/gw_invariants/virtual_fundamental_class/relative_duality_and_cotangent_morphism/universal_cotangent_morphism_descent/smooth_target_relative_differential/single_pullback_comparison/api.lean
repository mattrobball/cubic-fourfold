module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- `ringedToposSinglePullbackComparison` is natural in the module argument. -/
theorem ringedToposSinglePullbackComparison_naturality
    (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (μ : M ⟶ N) :
    (Sheaf.ringedToposTotalLeftPullback R S g).map
        ((DerivedCategory.singleFunctor _ n).map μ) ≫
      ringedToposSinglePullbackComparison g n N =
    ringedToposSinglePullbackComparison g n M ≫
      (DerivedCategory.singleFunctor _ n).map ((Sheaf.modulePullback R S g).map μ) := by
  letI : (Sheaf.modulePullback R S g).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  dsimp only [ringedToposSinglePullbackComparison]
  exact HodgeAtoms.derivedSingleCochainComparison_naturality_public _ _ _ n μ

end HodgeAtoms.Stack
