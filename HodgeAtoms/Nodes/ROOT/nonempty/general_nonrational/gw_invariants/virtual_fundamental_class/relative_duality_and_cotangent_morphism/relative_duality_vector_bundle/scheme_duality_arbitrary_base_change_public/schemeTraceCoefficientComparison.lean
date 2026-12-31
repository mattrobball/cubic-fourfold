module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceSource
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms











local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0











/-- In the Zariski derived category of all sheaves of modules, this is the comparison
from the ordinary sheaf dual in degree zero to the derived dual, characterized by the
ordinary evaluation map on the single complexes. -/
noncomputable def schemeDerivedSingleDual (X : Scheme.{0}) (V : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X V) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
    (single[X]).obj (SheafOfModules.dual V) ⟶
      (ihom ((single[X]).obj V)).obj (𝟙_ (DerivedCategory X.Modules)) := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
  letI := hV.1
  letI := hV.2
  let D := SheafOfModules.dual V
  let hD : Scheme.Modules.isFiniteLocallyFree X D :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) V
  let e := schemeDerivedSingleTensorIso X V D 0
    (schemeFiniteLocallyFree_flat X V hV) (schemeFiniteLocallyFree_flat X D hD)
  exact MonoidalClosed.curry (e.hom ≫ (single[X]).map ((ihom.ev V).app (𝟙_ X.Modules)) ≫
    (schemeDerivedTensorUnitIso X).inv)



/-- The canonical composite from the shifted single complex on the ordinary
sheaf dual tensored with `ω` to the trace-duality source. First identify the
shifted tensor with the tensor of the single complexes on the dual and `ω`;
then apply the derived internal-dual comparison for `V` and tensor with the
identity on the degree-minus-one single complex on `ω`. -/
noncomputable def schemeTraceCoefficientComparison
    {C : Scheme.{0}} (V ω : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (hω : Scheme.Modules.isFiniteLocallyFree C ω) :
    ((single[C]).obj (SheafOfModules.dual V ⊗ ω))⟦(1 : ℤ)⟧ ⟶ schemeTraceSource V ω := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  letI := hV.1
  letI := hV.2
  let D := SheafOfModules.dual V
  let hD : Scheme.Modules.isFiniteLocallyFree C D :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) V
  let ω1 := (DerivedCategory.singleFunctor C.Modules (-1)).obj ω
  let tensor := schemeDerivedSingleTensorIso C D ω (-1)
    (schemeFiniteLocallyFree_flat C D hD) (schemeFiniteLocallyFree_flat C ω hω)
  let singleShift := ((DerivedCategory.singleFunctors C.Modules).shiftIso (1 : ℤ) (-1) 0
    (by decide)).hom.app (D ⊗ ω)
  let toDual := schemeDerivedSingleDual C V hV
  exact singleShift ≫ tensor.inv ≫ (toDual ⊗ₘ 𝟙 ω1)




/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
