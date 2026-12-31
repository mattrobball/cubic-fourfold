module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
public import HodgeAtoms.Nodes.«def».scheme_slice_augmented_functions
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

local notation "Γₛ[" E "]" =>
  PresheafOfModules.presheaf (SheafOfModules.val (StackFiniteLocallyFreeModule.carrier E))
    ⋙ CategoryTheory.forget AddCommGrpCat

local notation "bundleTriple[" X "," E "]" =>
  Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)

/-- The total space of a rank-`r` finite locally free module on a Deligne–Mumford stack,
with its projection, universal section and augmentation-induced zero section. The
comparison from the opposite of the total stack's big site to the category of elements of
the section presheaf is an equivalence over the opposite of the base's big site. The augmented algebra of functions is
the direct image of the structure sheaf, with augmentation given by zero; its restriction to
each entire scheme slice is the augmented algebra of TauCeti's relative spectrum of
the symmetric algebra of the dual of the pullback bundle. -/
@[blueprint "def.algebraic_vector_bundle_total_space_zero_section"]
structure AlgebraicVectorBundleTotalSpaceZeroSection
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) (r : ℕ)
    (E : StackFiniteLocallyFreeModule X)
    extends HodgeAtoms.Stack.BundleTotalGeography X hX r E where
  algebra : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
    CommRingCat.{u}
  evaluate : (map bundleTriple[X, E].2.1).op ⋙ algebra.obj ⟶ 𝒪[bundleTriple[X, E].1].obj
  /-- The comparison exhibits the algebra as the direct image of the structure sheaf. -/
  isDirectImage : algebra.obj.IsRightKanExtension evaluate
  unit : 𝒪[X] ⟶ algebra
  unit_evaluate : Functor.whiskerLeft (map bundleTriple[X, E].2.1).op unit.hom ≫ evaluate =
    𝟙 (𝒪[bundleTriple[X, E].1].obj)
  augmentation : algebra ⟶ 𝒪[X]
  /-- Pullback of functions along the zero section is the augmentation. -/
  augmentation_zero :
    let zeroProj : (map bundleTriple[X, E].2.2).op ⋙ (map bundleTriple[X, E].2.1).op ≅ 𝟭 _ :=
      NatIso.op (mapCompIso bundleTriple[X, E].2.2 bundleTriple[X, E].2.1) ≪≫
        (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op) proj_zero)) ≪≫
        (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
    augmentation.hom =
      Functor.whiskerRight zeroProj.inv algebra.obj ≫
        Functor.whiskerLeft (map bundleTriple[X, E].2.2).op evaluate
  augmentation_unit : unit ≫ augmentation = 𝟙 𝒪[X]
  /-- On a scheme slice the algebra of functions, its unit, and its augmentation agree
  with those of `Spec Sym((x^*E)ᵛ)` and its scheme zero section. The isomorphism is one
  of presheaves of commutative rings on the entire slice and intertwines evaluation at
  each point classified by the universal section. -/
  chartAlgebra (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    let F := (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).op
    let G := (Over.forget x).op
    let Y := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj
      (E.pullback x))
    let A := schemeSliceAugmentedFunctions Y AddMonObj.zero
    ∃ e : G ⋙ algebra.obj ≅ F ⋙ A.left.right,
      Functor.whiskerLeft G unit.hom ≫ e.hom =
        Functor.whiskerLeft F A.left.hom ∧
      e.hom ≫ Functor.whiskerLeft F A.hom.right =
        Functor.whiskerLeft G augmentation.hom ∧
      ∀ (y : Pseudofunctor.CoGrothendieck bundleTriple[X, E].1.toSchPseudofunctor)
        (a : (map bundleTriple[X, E].2.1).obj y ⟶ x),
        let w := Over.mk a
        let q := F.unop.obj w
        let s := (E.pullbackIso x).hom.app (op w) (universal.1 (op y))
        let M := (Scheme.Modules.pullback q.hom).obj (E.pullback x).obj
        let t : q ⟶ Y := (totalSpaceHomEquiv (E.pullback x) q).symm
          ((Scheme.Modules.unitHomEquivTop M).symm s)
        let graph : q ⟶ Y ⨯ q := Limits.prod.lift t (𝟙 q)
        e.hom.app (op w) ≫ Scheme.Γ.map ((Over.forget x.base).map graph).op =
          evaluate.app (op y)

end HodgeAtoms

end

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms

universe u

/-- Transparent dot-notation alias for the provider's total stack on a total-space package. -/
abbrev AlgebraicVectorBundleTotalSpaceZeroSection.total
    {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (_bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    StackInGroupoids.{u} :=
  (Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)).1

/-- Transparent dot-notation alias for the provider's projection on a total-space package. -/
abbrev AlgebraicVectorBundleTotalSpaceZeroSection.proj
    {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (_bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    StackInGroupoids.Hom
      (Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)).1 X :=
  (Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)).2.1

/-- Transparent dot-notation alias for the provider's zero section on a total-space package. -/
abbrev AlgebraicVectorBundleTotalSpaceZeroSection.zero
    {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (_bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    StackInGroupoids.Hom X
      (Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)).1 :=
  (Stack.cartesianBundleSectionStack X (Stack.bundleSectionSheaf X E)).2.2

/-- Pointwise rank, recovered from the geography's constant-rank field. -/
theorem AlgebraicVectorBundleTotalSpaceZeroSection.rank_eq
    {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : x.base) :
    (E.pullback x).rank t = r :=
  Stack.BundleTotalGeography.rank_eq bundle.toBundleTotalGeography x t

end HodgeAtoms
