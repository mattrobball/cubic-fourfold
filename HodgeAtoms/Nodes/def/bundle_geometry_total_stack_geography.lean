module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».section_elements_precomp
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- The sheaf of abelian groups underlying a Cartesian finite locally free module, passed to
`cartesianBundleSectionStack`. Kept sealed so callers do not unfold `SheafOfModules.toSheaf`. -/
def bundleSectionSheaf (X : StackInGroupoids.{u}) (E : StackFiniteLocallyFreeModule X) :
    Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf _).obj E.carrier

end HodgeAtoms.Stack

end

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Γₛ[" E "]" =>
  PresheafOfModules.presheaf (SheafOfModules.val (StackFiniteLocallyFreeModule.carrier E))
    ⋙ CategoryTheory.forget AddCommGrpCat

local notation "bundleTriple[" X "," E "]" =>
  cartesianBundleSectionStack X (bundleSectionSheaf X E)

/-- The geometric part of the total-space package for the triple
`cartesianBundleSectionStack X ((SheafOfModules.toSheaf _).obj E.carrier)`: Deligne–Mumford
structure, identity composite of projection and zero section, constant rank, universal
section, representing equivalence, and zero value. -/
@[blueprint "bundle_geometry_total_stack_geography"]
structure BundleTotalGeography (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) (r : ℕ)
    (E : StackFiniteLocallyFreeModule X) where
  total_is_dm : IsDeligneMumford bundleTriple[X, E].1
  proj_zero : Pseudofunctor.StrongTrans.vcomp bundleTriple[X, E].2.2 bundleTriple[X, E].2.1 =
    Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  /-- Every scheme pullback of `E` has constant rank `r`. The pointwise equation is
  `BundleTotalGeography.rank_eq`. -/
  rank_const (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    FiniteLocallyFreeSheaf.isConstantRank x.base r (E.pullback x)
  /-- A universal section over the total stack, natural for every arrow of its big site. -/
  universal : ((map bundleTriple[X, E].2.1).op ⋙ Γₛ[E]).sections
  /-- The universal section identifies objects and arrows over the base with those of the
  category of elements, via the shared section comparison. -/
  represents :
    (sectionElementsPrecomp (map bundleTriple[X, E].2.1).op Γₛ[E] universal).IsEquivalence
  /-- Under the representing equivalence the provider's zero section gives the zero element. -/
  zero_universal (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    universal.1 (op ((map bundleTriple[X, E].2.2).obj x)) =
      (0 : E.carrier.val.obj (op ((map bundleTriple[X, E].2.1).obj ((map bundleTriple[X, E].2.2).obj x))))

end HodgeAtoms.Stack

end

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transparent dot-notation alias for the provider's total stack on a geography value. -/
abbrev BundleTotalGeography.total {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (_G : BundleTotalGeography X hX r E) :
    StackInGroupoids.{u} :=
  (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1

/-- Transparent dot-notation alias for the provider's projection on a geography value. -/
abbrev BundleTotalGeography.proj {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (_G : BundleTotalGeography X hX r E) :
    StackInGroupoids.Hom
      (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1 X :=
  (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.1

/-- Transparent dot-notation alias for the provider's zero section on a geography value. -/
abbrev BundleTotalGeography.zero {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (_G : BundleTotalGeography X hX r E) :
    StackInGroupoids.Hom X
      (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1 :=
  (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.2

/-- Constant rank on a scheme slice gives the pointwise rank equation via
`FiniteLocallyFreeSheaf.isConstantRank_iff`. -/
theorem BundleTotalGeography.rank_eq {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X} (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : x.base) :
    (E.pullback x).rank t = r :=
  (FiniteLocallyFreeSheaf.isConstantRank_iff (E.pullback x) r).mp (G.rank_const x) t

end HodgeAtoms.Stack
