module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])

/-- The derived pullback of a single finite locally free module in degree `n` is isomorphic to
the single module pullback in degree `n`. -/
@[blueprint "HodgeAtoms.Stack.dmStackDerivedPullback_single_iso"]
theorem dmStackDerivedPullback_single_iso
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : SheafOfModules.{u + 1} (Oet[X]))
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) (n : ℤ) :
    Nonempty ((dmStackDerivedPullback g hX hX').obj
        ((DerivedCategory.singleFunctor (Mod[X]) n).obj V) ≅
      (DerivedCategory.singleFunctor (Mod[X']) n).obj (dmModulePullbackObj hX hX' g V)) := by
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  have hFlat : Flat.{u + 1} (Ring[X]) V :=
    Sheaf.isFiniteLocallyFree_flat (Ring[X]) V hV
  have hIso : IsIso (ringedToposSinglePullbackComparison φ n V) :=
    singlePullbackIsIsoOfFlat (Ring[X]) (Ring[X']) φ V hFlat n
  exact ⟨@asIso _ _ _ _ _ hIso⟩

/-- Module pullback along a morphism of Deligne–Mumford stacks sends an invertible sheaf to a
finite locally free sheaf. -/
@[blueprint "HodgeAtoms.Stack.isFiniteLocallyFree_dmModulePullbackObj_of_isInvertible"]
theorem isFiniteLocallyFree_dmModulePullbackObj_of_isInvertible
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (L : SheafOfModules.{u + 1} (Oet[X]))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := Oet[X]) L] :
    SheafOfModules.isFiniteLocallyFree (Oet[X']) (dmModulePullbackObj hX hX' g L) := by
  have hInv : TauCeti.SheafOfModules.IsInvertible (R := Oet[X'])
      (dmModulePullbackObj hX hX' g L) :=
    HodgeAtoms.Stack.isInvertible_modulePullback (Ring[X]) (Ring[X'])
      (inducedEtaleRingedToposMorphism g hX hX') L
  haveI := hInv
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack

