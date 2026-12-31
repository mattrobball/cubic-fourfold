module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeSingleIsFlatKFlat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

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









set_option synthInstance.maxSize 512 in
/-- The tensor of a flat degree-zero sheaf with a flat sheaf in degree (n),
computed by the single-row totalization isomorphism. -/
noncomputable def schemeDerivedSingleTensorIso (X : Scheme.{0})
    (M N : X.Modules) (n : ℤ) (hM : _root_.Flat X.sheaf M) (hN : _root_.Flat X.sheaf N) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    (single[X]).obj M ⊗ (DerivedCategory.singleFunctor X.Modules n).obj N ≅
      (DerivedCategory.singleFunctor X.Modules n).obj (M ⊗ N) := by
  letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  let K := (CochainComplex.singleFunctor X.Modules 0).obj M
  let T := (CochainComplex.singleFunctor X.Modules n).obj N
  let row := ((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso M).app T
  let e := (HomologicalComplex.singleMapHomologicalComplex
    (tensorLeft M) (ComplexShape.up ℤ) n).app N
  exact schemeDerivedFlatTensorIso X K T
      (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N n hN) ≪≫
    DerivedCategory.Q.mapIso (row ≪≫ e)









/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
