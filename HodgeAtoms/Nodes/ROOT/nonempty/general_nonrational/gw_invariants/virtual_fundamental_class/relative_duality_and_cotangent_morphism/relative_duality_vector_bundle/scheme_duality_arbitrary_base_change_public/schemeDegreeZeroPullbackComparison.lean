module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDeriv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.instHasRightDerivedFunctorHomologicalComplexIntModulesUpDeri
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

attribute [local instance] _root_.HodgeAtoms.instHasRightDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPushforwardQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "R[" f "]" => Stacks.Duality.derivedPushforward f


/-- Derived pullback of a degree-zero sheaf, compared with the single complex on the
underived pullback, via the left-derived counit. -/
noncomputable def schemeDegreeZeroPullbackComparison
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (M : C.Modules) :
    L[g'].obj ((DerivedCategory.singleFunctor C.Modules 0).obj M) ⟶
      (DerivedCategory.singleFunctor C'.Modules 0).obj
        ((Scheme.Modules.pullback g').obj M) :=
  derivedSingleCochainComparison (Scheme.Modules.pullback g') L[g'] α[g'] 0 M

/-- `Lg^* Rf_* M → Rf'_* (g')^* M` for a degree-zero sheaf, the base-change mate
followed by the degree-zero pullback comparison. -/
noncomputable def schemeDerivedSheafBaseChange
    {C S C' S' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S') (g : S' ⟶ S) (g' : C' ⟶ C)
    (w : g' ≫ f = f' ≫ g) (M : C.Modules) :
    L[g].obj (R[f].obj ((DerivedCategory.singleFunctor C.Modules 0).obj M)) ⟶
      R[f'].obj ((DerivedCategory.singleFunctor C'.Modules 0).obj
        ((Scheme.Modules.pullback g').obj M)) :=
  (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app
      ((DerivedCategory.singleFunctor C.Modules 0).obj M) ≫
    R[f'].map (schemeDegreeZeroPullbackComparison g' M)






















/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
