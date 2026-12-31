module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDimChart
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
public import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_pair_comparison

public section

noncomputable section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

section Helpers

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- The coefficient object `ULift ℤ` in `ModuleCat ℤ`. -/
abbrev BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The coefficient object `ℤ` in `ModuleCat ℤ`. -/
abbrev BZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The `ULift ℤ`/`ℤ` comparison is natural along maps of pairs. -/
theorem ulift_naturality {P P' : TopPair.{0}} (f : P ⟶ P') (d : ℕ)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P' BU ℤ Int.instCommRing.toRing
      Linear.preadditiveIntLinear BU d) :
    (singularCohomologyPairULiftIso ℤ ℤ P d).hom
        (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
          Linear.preadditiveIntLinear BU P P' f d α) =
      @TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BZ ℤ _
        ModuleCat.instLinear BZ P P' f d
        ((singularCohomologyPairULiftIso ℤ ℤ P' d).hom α) := by
  calc (singularCohomologyPairULiftIso ℤ ℤ P d).hom
        (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
          Linear.preadditiveIntLinear BU P P' f d α)
      = P.uliftIntegralCohomologyEquiv d
          (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
            Linear.preadditiveIntLinear BU P P' f d α) :=
        (uliftIntegralCohomologyEquiv_eq_pairULiftIso P d _).symm
    _ = @TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BZ ℤ _
          ModuleCat.instLinear BZ P P' f d (P'.uliftIntegralCohomologyEquiv d α) :=
        TopPair.uliftIntegralCohomologyEquiv_naturality f d α
    _ = @TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BZ ℤ _
          ModuleCat.instLinear BZ P P' f d
          ((singularCohomologyPairULiftIso ℤ ℤ P' d).hom α) := by
        rw [uliftIntegralCohomologyEquiv_eq_pairULiftIso]

end Helpers

end HodgeAtoms
