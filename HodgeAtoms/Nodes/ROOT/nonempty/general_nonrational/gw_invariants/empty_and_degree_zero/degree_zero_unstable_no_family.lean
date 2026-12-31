module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stable_contracted_curve_three_markings
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- There is no genus-zero stable map over `Spec ℂ` of class zero with fewer than three markings. -/
@[blueprint "degree_zero_unstable_no_complex_family"]
theorem degreeZero_unstable_no_complex_family
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : n < 3) :
    IsEmpty ((degreeStableMapProperty Y n 0).prop
      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).FullSubcategory := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ξ, hξ⟩ := x
  have hcontr := degreeZero_contracts_all_components Y n ξ (degreeStableMapProperty_degree hξ)
  have hstable : PrestableMap.IsStableMap ξ.of.obj := degreeStableMapProperty_stable hξ
  have h3 := stable_contracted_curve_three_markings ξ.of.obj ξ.of.property hstable hcontr
  omega

end HodgeAtoms
