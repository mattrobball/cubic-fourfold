module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_excision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_trivial
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Integral trivializations of the tensor line kill the simple contact factor,
including the off-divisor case of exponent zero. -/
theorem contact_cap_zero_of_integral (K : Type u) [Field K]
    (Q : StackInGroupoids.{u})
    (N L : StackFiniteLocallyFreeModule Q)
    (hN : ∀ (z : Q.toSchPseudofunctor.CoGrothendieck) (t : z.base), (N.pullback z).rank t = 1)
    (hL : ∀ (z : Q.toSchPseudofunctor.CoGrothendieck) (t : z.base), (L.pullback z).rank t = 1)
    (k : ℕ) (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (g : StackInGroupoids.Hom X.X Q)
    (h : ∀ W : IntegralClosedSubstack X,
      Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
        (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor N (stackLineNatPow L k)))).carrier ≅
          (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier)) :
    letI := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g N 1 hN))
    letI := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g L 1 hL))
    ∀ (d : ℤ) (x : rationalChowGroup X.X d),
      firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) d x +
        (k : ℚ) • firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback g L)) d x = 0 := by
  intro d x
  let := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g N 1 hN))
  let := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g L 1 hL))
  let B := stackLineNatPow L k
  have hb := stackLineNatPow_rank_one L hL k
  have hr := stackFiniteLocallyFree_tensor_rank_one N B 1 hN hb
  have hb' := stackFiniteLocallyFree_pullback_rank g B 1 hb
  have hr' := stackFiniteLocallyFree_pullback_rank g _ 1 hr
  have ht := stackFiniteLocallyFree_tensor_rank_one _ _ 1
    (stackFiniteLocallyFree_pullback_rank g N 1 hN) hb'
  let := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 hb')
  let := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 hr')
  let := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 ht)
  have hv := DFunLike.congr_fun
    (firstChernChowOperation_zero_of_integral_trivial X hX _ hr' h d) x
  rw [LinearMap.zero_apply] at hv
  obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso g N B
  obtain ⟨ee⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e
  rw [firstChernChowOperation_iso X hX _ _ ee d,
    firstChernChowOperation_stackTensor X hX _ _ d, LinearMap.add_apply] at hv
  rw [← firstChernChowOperation_stackLineNatPow X hX g L hL k d x]
  exact hv

end HodgeAtoms.Stack
