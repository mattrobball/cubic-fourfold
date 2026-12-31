module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Data.Int.Interval

/-!
# Proper pushforward of rational cycles on Deligne–Mumford stacks

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`cyclePushforward` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers). The base field is kept: the degree `[K(W) : K(p(W))]` is the degree of the extension of
function fields of dense affine opens of the coarse spaces, whose finiteness in the
equal-dimension case is the dimension formula for varieties (`compatibleDenseAffineOpens`).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward `p_* : Z_k(X)_ℚ ⟶ Z_k(Y)_ℚ` of rational cycles along a proper morphism
`p : X ⟶ Y` over `K` of separated Deligne–Mumford stacks of finite type over a field `K`. A
generator `[W]` goes to `0` when the reduced image `p(W)` has dimension different from `k`;
otherwise to `deg(W/p(W)) [p(W)]`, where `deg(W/p(W)) = [K(W) : K(p(W))] · e(p(W)) / e(W)`: the
degree of the extension of function fields of compatible dense affine opens of the coarse spaces,
times the ratio of generic stabilizer orders. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.cycle_pushforward"]
def cyclePushforward {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ) :
    rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k →ₗ[ℚ]
      rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k := by
  classical
  apply Finsupp.linearCombination ℚ
  intro w
  obtain ⟨W, -⟩ := w
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  let q := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))
  -- The full witnesses of `compatibleDenseAffineOpens` are used directly:
  -- `A`, `B`, `g` are the ones with coarse-space compatibility, affineness/density,
  -- and the finite-extension clause, not arbitrary integral schemes.
  let A := Classical.choose (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2)
  let B := Classical.choose (Classical.choose_spec (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2))
  let g : A ⟶ B := Classical.choose (Classical.choose_spec (Classical.choose_spec (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2)))
  have hA : AlgebraicGeometry.IsIntegral A := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2)))).1
  have hB : AlgebraicGeometry.IsIntegral B := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2)))).2.1
  have hg : IsDominant g := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (compatibleDenseAffineOpens W V q (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).1 (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))).2.2)))).2.2.1
  letI := hA
  letI := hB
  letI := hg
  by_cases hd : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    let degree : ℕ := Module.finrank B.functionField A.functionField
    exact Finsupp.single ⟨V, hd⟩ ((degree : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X W : ℚ))
  · exact 0

/- Sealed: users work through the defining equation (`unfold cyclePushforward`,
`cyclePushforward.eq_1`) or the stated lemmas, never by unfolding the body in unification. -/
attribute [irreducible] cyclePushforward

end HodgeAtoms.Stack

