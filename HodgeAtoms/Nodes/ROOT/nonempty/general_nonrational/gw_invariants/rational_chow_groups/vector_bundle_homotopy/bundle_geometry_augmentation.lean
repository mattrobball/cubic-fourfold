module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra
public import HodgeAtoms.Nodes.«def».scheme_slice_augmented_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation_steps
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

/-- The augmentation part together with the chart algebra: on a geography and function algebra,
the augmentation to the base, its compatibility with the zero section and the unit, and the
identification with the augmented algebra of the scheme slice. -/
@[blueprint "bundle_geometry_augmentation"]
structure BundleAugmentation {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} {G : BundleTotalGeography X hX r E}
    (A : BundleFunctionAlgebra G) where
  augmentation : A.algebra ⟶ 𝒪[X]
  augmentation_zero :
    let zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
      NatIso.op (mapCompIso G.zero G.proj) ≪≫
        (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op) G.proj_zero)) ≪≫
        (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
    augmentation.hom =
      Functor.whiskerRight zeroProj.inv A.algebra.obj ≫
        Functor.whiskerLeft (map G.zero).op A.evaluate
  augmentation_unit : A.unit ≫ augmentation = 𝟙 𝒪[X]
  chartAlgebra (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    let F := (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).op
    let G' := (Over.forget x).op
    let Y := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj
      (E.pullback x))
    let A' := schemeSliceAugmentedFunctions Y AddMonObj.zero
    ∃ e : G' ⋙ A.algebra.obj ≅ F ⋙ A'.left.right,
      Functor.whiskerLeft G' A.unit.hom ≫ e.hom =
        Functor.whiskerLeft F A'.left.hom ∧
      e.hom ≫ Functor.whiskerLeft F A'.hom.right =
        Functor.whiskerLeft G' augmentation.hom ∧
      ∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
        (a : (map G.proj).obj y ⟶ x),
        let w := Over.mk a
        let q := F.unop.obj w
        let s := (E.pullbackIso x).hom.app (op w) (G.universal.1 (op y))
        let M := (Scheme.Modules.pullback q.hom).obj (E.pullback x).obj
        let t : q ⟶ Y := (totalSpaceHomEquiv (E.pullback x) q).symm
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s)
        let graph : q ⟶ Y ⨯ q := Limits.prod.lift t (𝟙 q)
        e.hom.app (op w) ≫ Scheme.Γ.map ((Over.forget x.base).map graph).op =
          A.evaluate.app (op y)

/-- A function algebra on a total-stack geography carries an augmentation to the base, matching
the zero section and the unit, identified with the augmented algebra of the scheme slice. -/
@[blueprint "bundle_geometry_augmentation_exists"]
theorem bundleGeometry_augmentationExists {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X} {G : BundleTotalGeography X hX r E}
    (A : BundleFunctionAlgebra G) :
    Nonempty (BundleAugmentation A) := by
  obtain ⟨augmentation, hzero, hunit⟩ := bundleGeometry_augmentationBaseExists A
  refine ⟨{ augmentation := augmentation
            augmentation_zero := hzero
            augmentation_unit := hunit
            chartAlgebra := ?_ }⟩
  intro x
  exact bundleGeometry_augmentationChartExists A augmentation hzero hunit x

end HodgeAtoms.Stack
