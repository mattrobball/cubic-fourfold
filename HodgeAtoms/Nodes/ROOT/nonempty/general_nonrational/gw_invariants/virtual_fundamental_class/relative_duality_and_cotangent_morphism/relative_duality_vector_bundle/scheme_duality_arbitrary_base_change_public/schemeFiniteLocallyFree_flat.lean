module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard



















/-- Finite locally free sheaves are flat by their sheaf-valued duality adjunction. -/
@[blueprint "HodgeAtoms.schemeFiniteLocallyFree_flat"]
theorem schemeFiniteLocallyFree_flat (X : Scheme.{0}) (M : X.Modules)
    (hM : Scheme.Modules.isFiniteLocallyFree X M) : _root_.Flat X.sheaf M := by
  letI := hM.1
  letI := hM.2
  letI : Closed M := (Scheme.Modules.instMonoidalClosed X).closed M
  let D : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  letI : ExactPairing D M := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := M)
  letI : ExactPairing M D := BraidedCategory.exactPairing_swap D M
  letI : (tensorLeft M).IsRightAdjoint := (tensorLeftAdjunction M D).isRightAdjoint
  exact (exactFunctor_iff (C := X.Modules) (D := X.Modules) (tensorLeft M)).2
    ⟨inferInstance, inferInstance⟩











/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
