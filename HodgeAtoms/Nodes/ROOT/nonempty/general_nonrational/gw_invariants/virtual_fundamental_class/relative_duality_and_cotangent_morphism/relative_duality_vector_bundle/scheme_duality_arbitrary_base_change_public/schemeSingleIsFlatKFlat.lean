module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Data.Fintype.Order
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.CategoryTheory.Monoidal.Limits
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard


















/-- A flat sheaf in one degree is a flat-term K-flat complex. -/
theorem schemeSingleIsFlatKFlat (X : Scheme.{0}) (M : X.Modules) (n : ℤ)
    (hM : _root_.Flat X.sheaf M) :
    letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    let K := (CochainComplex.singleFunctor X.Modules n).obj M
    CochainComplex.IsKFlat K ∧ ∀ i, _root_.Flat X.sheaf (K.X i) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : Limits.PreservesFiniteLimits (tensorLeft M) := hM.1
  refine ⟨CochainComplex.isKFlat_single_of_flat M n, ?_⟩
  intro i
  by_cases hi : i = n
  · subst i
    exact (exactFunctor X.Modules X.Modules).prop_of_iso
      ((tensoringLeft X.Modules).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n M).symm) hM
  · let U := HomologicalComplex.tensorUnit X.Modules (ComplexShape.up ℤ)
    have hU : Limits.IsZero (U.X 1) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ X.Modules) 1 (by decide)
    have hK := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi
    exact (exactFunctor X.Modules X.Modules).prop_of_iso
      ((tensoringLeft X.Modules).mapIso (hU.iso hK)) (unit_flat_terms X.sheaf 1)












/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
