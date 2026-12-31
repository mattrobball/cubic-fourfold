module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.EquivalenceRelation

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


local notation "R[" f "]" => Stacks.Duality.derivedPushforward f






/-- Dualizing line of the underlying nodal morphism. The provider's base scheme
parameters are definitionally irrelevant to the line. -/
local notation "ω[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

/-- The coefficient sheaf used in relative duality. -/
local notation "W[" f ", " V "]" => SheafOfModules.dual V ⊗ ω[f]

/-- The unshifted base-change map for the dualizing coefficient sheaf. -/
noncomputable def schemeNodalCoefficientBaseChange
    {S C S' C' : Scheme.{0}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g)
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    L[g].obj (R[f].obj ((single[C]).obj W[f, V])) ⟶
      R[f'].obj ((single[C']).obj W[f', (Scheme.Modules.pullback g').obj V]) := by
  letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  letI : V.IsFinitePresentation := hV.2
  let b := (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
    (inferInstance : PrestableFamily f) sq
  exact schemeDerivedSheafBaseChange f f' g g' sq.w W[f, V] ≫
    R[f'].map ((single[C']).map (schemeCoefficientPullback g' V ω[f] ω[f'] b.hom))
















/- The tensor and unit comparisons are separate localization steps. -/




/-- The shift of the coefficient base-change map, with left derived pullback
commuted past the shift. -/
noncomputable def schemeNodalCoefficientBaseChangeShifted
    {S C S' C' : Scheme.{0}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g)
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    L[g].obj ((R[f].obj ((single[C]).obj W[f, V]))⟦(1 : ℤ)⟧) ⟶
      (R[f'].obj ((single[C']).obj W[f', (Scheme.Modules.pullback g').obj V]))⟦(1 : ℤ)⟧ :=
  letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  let lShift := totalLeftDerivedShiftIso
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)
  lShift.hom.app (R[f].obj ((single[C]).obj W[f, V])) ≫
    (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
      (schemeNodalCoefficientBaseChange sq V hV)








end HodgeAtoms
