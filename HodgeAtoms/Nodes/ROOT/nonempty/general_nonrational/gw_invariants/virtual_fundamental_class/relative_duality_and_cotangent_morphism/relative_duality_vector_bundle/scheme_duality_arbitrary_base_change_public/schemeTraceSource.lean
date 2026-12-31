module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms











local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0













/-- The source complex in the trace-duality provider. -/
noncomputable def schemeTraceSource {C : Scheme.{0}} (V ω : C.Modules) :
    DerivedCategory C.Modules :=
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  (ihom ((single[C]).obj V)).obj (𝟙_ (DerivedCategory C.Modules)) ⊗
    (DerivedCategory.singleFunctor C.Modules (-1)).obj ω





/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
