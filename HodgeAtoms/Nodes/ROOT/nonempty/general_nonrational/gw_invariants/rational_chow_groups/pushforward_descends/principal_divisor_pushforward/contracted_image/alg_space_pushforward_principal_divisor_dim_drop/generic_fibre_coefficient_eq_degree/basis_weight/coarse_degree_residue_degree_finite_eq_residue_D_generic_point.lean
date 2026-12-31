module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_map_dim_eq_closure_univ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of the source integral closed substack `W` mapping to the generic
point of the target integral closed substack `V` under a proper morphism of
equal-dimensional integral closed substacks is itself generic in `W`: the
point map is closed (properness) with equal dimensions. Step of
`contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_finite_eq_residue`. -/
@[blueprint "finite_eq_residue_D_generic_point"]
theorem genericFibre_basisWeight_coarseDegreeResidueDegree_finiteEqResidue_D_genericPoint
    {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdim : W.dimension = V.dimension)
    {F : Type u} [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (ξ : StackPoints W.W.toStack)
    (hξ : stackPointsMap q.left ξ =
      StackPoints.ofScheme rV (IsLocalRing.closedPoint F)) :
    closure {ξ} = Set.univ := by
  have hVprops := closedSubstack_inherits_stack_properties X V
  have hQS : QuasiSober (StackPoints V.W.toStack) :=
    stackPoints_quasiSober (V.W.toStackOver X) hVprops
  have hT0 : T0Space (StackPoints V.W.toStack) :=
    ⟨fun x y hxy => rationalCycleBasisT0 (V.W.toStackOver X) hVprops y x
      (inseparable_iff_closure_eq.mp hxy)⟩
  obtain ⟨d, hdW⟩ := integralClosedSubstack_dimension_eq_natCast W
  have hdimX : topologicalKrullDim (StackPoints W.W.toStack) = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension S W
    rw [hdW] at h
    exact h
  have hdimY : topologicalKrullDim (StackPoints V.W.toStack) = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension X V
    rw [← hdim, hdW] at h
    exact h
  have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap q.left) := by
    obtain ⟨f, hfcont, hf⟩ := stackPoints_map_continuous q.left
    have hfeq : f = stackPointsMap q.left := by
      funext y
      induction y using Quot.ind with
      | _ a => exact (hf a).trans (stackPointsMap_mk q.left a.S a.isSpecOfField a.x).symm
    rwa [hfeq] at hfcont
  exact closure_eq_univ_of_isClosedMap_of_dim_eq (X := StackPoints W.W.toStack)
    (Y := StackPoints V.W.toStack) (f := stackPointsMap q.left)
    (x := ξ)
    (η := StackPoints.ofScheme rV (IsLocalRing.closedPoint F)) W.irreducible hQS hT0 hcont
    (isClosedMap_stackPointsMap_of_isProper (closedSubstack_inherits_stack_properties S W)
      hVprops q hq) hdimX hdimY hgen hξ

end HodgeAtoms.Stack
