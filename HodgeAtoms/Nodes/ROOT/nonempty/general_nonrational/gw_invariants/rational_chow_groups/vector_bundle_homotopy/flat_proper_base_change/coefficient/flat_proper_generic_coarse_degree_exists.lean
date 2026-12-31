module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A proper dense-image morphism `q : W ⟶ V` of integral closed substacks
over a field has a coarse degree: the compatible dense affine opens of the
coarse spaces (`compatibleDenseAffineOpens`) are exactly the witnesses in
`HasCoarseDegree`, with `d` the finrank of the function fields through the
coarse chart map `g`. Step of `stack_flat_proper_generic_fibre_finite`. -/
@[blueprint "flat_proper_generic_coarse_degree_exists"]
theorem flatProperGenericCoarseDegreeExists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    ∃ d : ℕ, HasCoarseDegree W V q d := by
  obtain ⟨A, B, g, hA, hB, hg, f, jA, jB, hfdense, hπf, hAaff, hAne, hBaff, hBne,
    hjA, hjAdense, hjB, hjBdense, hgcomm, _hfin⟩ :=
    compatibleDenseAffineOpens W V q hq hdense
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  refine ⟨Module.finrank B.functionField A.functionField, A, B, g, hA, hB, hg, f, jA, jB,
    hfdense, hπf, hAaff, hAne, hBaff, hBne, hjA, hjAdense, hjB, hjBdense, hgcomm, rfl⟩

end HodgeAtoms.Stack
