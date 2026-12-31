module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The pushforward coefficient of an integral closed substack `W'` at an integral closed
substack `V'` of the target, written out through the compatible dense affine opens of the
coarse spaces and the generic stabilizer orders: the degree of the function-field extension
(finite since both substacks have dimension `k`) times the ratio of the generic stabilizer
orders when `V'` is the reduced image of `W'`, both `W'` and that reduced image have
dimension `k`, and `0 ≤ k`, and `0` otherwise. For `W'` and `V'` both of dimension `k`
with `0 ≤ k`, the chart coefficient equals the coefficient of the index of `V'` in
`cyclePushforward` applied to the generator `[W']`. -/
@[blueprint "stack_flat_proper_chart_push_coefficient"]
noncomputable def chartPushCoefficient {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (W' : IntegralClosedSubstack X) (V' : IntegralClosedSubstack Y) : ℚ :=
  let V := Classical.choose (reducedImageFactorization hX hY p hp W')
  if _h : V = V' ∧ V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧
      W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k then
    let q := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (reducedImageFactorization hX hY p hp W'))))
    let σ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (reducedImageFactorization hX hY p hp W'))))
    let D := compatibleDenseAffineOpens W' V q σ.1 σ.2.2
    let A := Classical.choose D
    let B := Classical.choose (Classical.choose_spec D)
    let g : A ⟶ B := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
    have hA : AlgebraicGeometry.IsIntegral A :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
    have hB : AlgebraicGeometry.IsIntegral B :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
    have hg : IsDominant g :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
    letI := hA
    letI := hB
    letI := hg
    letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    (Module.finrank B.functionField A.functionField : ℚ) *
      (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X W' : ℚ)
  else 0

end HodgeAtoms.Stack
