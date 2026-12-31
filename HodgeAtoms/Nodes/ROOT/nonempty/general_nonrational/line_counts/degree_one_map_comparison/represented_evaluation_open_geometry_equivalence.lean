module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.dm_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

@[blueprint "represented_evaluation_open_geometry_equivalence"]
theorem representedEvaluationOpenGeometryEquivalence
    {B : Scheme.{0}} {TStack U : StackOver B}
    (Φ : StackOver.Hom TStack U)
    (hΦ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv Φ.left)
    (hU : IsSeparatedDMFiniteType U)
    (hT : SmoothAlgebraicStackOfDimension TStack 6) :
    IsSeparatedDMFiniteType TStack ∧ SmoothAlgebraicStackOfDimension U 6 := by
  obtain ⟨e', he'⟩ := equivalence_invariance_inverse Φ hΦ
  have hDiagU := unramified_diagonal_of_dm U.X hU.1
  obtain ⟨-, hDiagT⟩ := equivalence_invariance_dm_diagonal e'.left he' ⟨hU.1.isAlgebraicStack, hDiagU⟩
  have hDMT : IsDeligneMumford TStack.X := (dm_etale_atlas_criterion TStack.X hT.1).mp hDiagT
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack TStack :=
    equivalence_invariance_finite_type e' he' hU.2.2
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack TStack :=
    equivalence_invariance_separated e' he' hU.2.1
  have hUSmooth : IsSmoothOver U := IsSmoothOver.ofFiberwiseEquiv Φ hΦ hT.2.1
  have hUDim : ∀ y : GeometricPoint U.X, HasDimensionAt U y 6 :=
    hasDimensionAt_of_isFiberwiseEquiv Φ hΦ hT.2.2
  exact ⟨⟨hDMT, hSep, hFT⟩, ⟨hU.1.isAlgebraicStack, hUSmooth, hUDim⟩⟩

end HodgeAtoms
