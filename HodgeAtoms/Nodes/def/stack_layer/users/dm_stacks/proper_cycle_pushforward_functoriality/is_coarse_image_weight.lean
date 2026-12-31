module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension

/-!
# The canonical coarse image weight of an integral closed substack

The weight attached to an integral closed substack `W` of a separated
finite-type Deligne-Mumford stack `X` over `Spec K`, relative to the coarse
moduli space `MX` of `X` with its coarse map, a dimension situation `D` over
`Spec K`, the restriction of `MX` to the big fppf site of `D` identified with
a good algebraic space `X'`, is the generic degree (Stacks 0AD6, read through
`IntegralClosedSubspace.degreeOverImage`) of the map induced by the inclusion
of `W` from the selected coarse space of `W` to its reduced image in the
restriction of `MX`.  Positivity alone does not characterize the weight, and
no arbitrary positive scaling is allowed: `m` is that degree, read in `ℚ`.
This is the reusable definition planned for the weighted degree clauses of
`space_coarse_core_data` and `space_coarse_degree_one`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The canonical coarse image weight of an integral closed substack: see the
file docstring. -/
@[blueprint "is_coarse_image_weight"]
def isCoarseImageWeight {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (hDbase : D.base = Spec (CommRingCat.of K))
    {MX : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    {πX : StackOver.Hom X (StackOver.ofAlgSpace MX)}
    {qMX : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left ⟶
      yoneda.obj D.base}
    (hqMX : qMX ≫ yoneda.map (eqToHom hDbase) = MX.hom.hom)
    {X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (hX' : D.IsGood sX')
    {αX : (StacksBridge.spaceRestriction D.site D.base D.base_mem
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor ≅ X'}
    (W : IntegralClosedSubstack X) (m : ℚ) : Prop :=
  0 < m ∧
  ∃ j : (selectedCoarseDenseAffineOpen X W).1.left ⟶ MX.left,
    j ≫ MX.hom = (selectedCoarseDenseAffineOpen X W).1.hom ∧
    Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen X W).2.1.left.vcomp (ofPresheafHom j.hom))
      ((W.W.inclusionOver X).left.vcomp πX.left)) ∧
    ∃ hGood : D.IsGood ((StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) ≫ sX'),
    ∃ Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem
        (StacksBridge.spaceRestriction D.site D.base D.base_mem
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
            (selectedCoarseDenseAffineOpen X W).1.left) (j.hom ≫ qMX)).toFunctor,
      Z.subspace = ⊤ ∧
      m = (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D
        ((StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) ≫ sX') sX' hGood hX'
        (StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) Z : ℚ)

end HodgeAtoms.Stack
