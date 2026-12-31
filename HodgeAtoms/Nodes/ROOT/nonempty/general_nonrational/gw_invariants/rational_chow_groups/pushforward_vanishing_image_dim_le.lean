module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward
import Mathlib.Topology.Order.WithTop

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- If the reduced image of every integral closed substack of `M` has dimension at most `d`
and `d < k`, then the cycle pushforward in degree `k` is the zero map: every generator
`[W]` goes to a divisor supported on the reduced image of dimension `< k`, hence to zero. -/
theorem cyclePushforward_eq_zero_of_image_dimension_le
    (M P : StackOver (Spec (CommRingCat.of ℂ)))
    (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P)
    (ev : StackOver.Hom M P) (evProper : IsProperMorphismDMStacks hM hP ev)
    (d : ℕ) (k : ℤ) (hD : 0 ≤ k) (hdk : (d : ℤ) < k)
    (himage : ∀ W : IntegralSubstack.IntegralClosedSubstack M,
        (Classical.choose (reducedImageFactorization hM hP ev evProper W)).dimension ≤
          (d : WithBot ℕ∞)) :
    cyclePushforward hM hP ev evProper k = 0 := by
  classical
  rw [cyclePushforward_eq]
  apply LinearMap.ext
  intro c
  change Finsupp.linearCombination ℚ _ c = 0
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hdim_le := himage w.1
  have hne_dim :
      ¬ ((Classical.choose (reducedImageFactorization hM hP ev evProper w.1)).dimension =
        WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) := by
    rintro ⟨heq, _⟩
    rw [heq] at hdim_le
    have hnat : Int.toNat k ≤ d := by exact_mod_cast hdim_le
    omega
  simp only [dite_eq_right hne_dim, smul_zero]

/-- If the reduced image of every integral closed substack of `M` has dimension at most `d`
and `d < k`, then the pushforward of every rational `k`-dimensional Chow class vanishes. -/
theorem chowProperPushforward_eq_zero_of_image_dimension_le
    (M P : StackOver (Spec (CommRingCat.of ℂ)))
    (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P)
    (ev : StackOver.Hom M P) (evProper : IsProperMorphismDMStacks hM hP ev)
    (d : ℕ) (k : ℤ) (hD : 0 ≤ k) (hdk : (d : ℤ) < k)
    (himage : ∀ W : IntegralSubstack.IntegralClosedSubstack M,
        (Classical.choose (reducedImageFactorization hM hP ev evProper W)).dimension ≤
          (d : WithBot ℕ∞)) :
    ∀ c : rationalChowGroup M.X k, chowProperPushforward ℂ k hM hP ev evProper c = 0 := by
  intro c
  have hcycle0 :=
    cyclePushforward_eq_zero_of_image_dimension_le M P hM hP ev evProper d k hD hdk himage
  unfold chowProperPushforward
  dsimp only [LinearMap.comp_apply]
  have hmapQ : (rationalEquivalenceSubspace ℂ M hM k).mapQ
      (rationalEquivalenceSubspace ℂ P hP k)
      (cyclePushforward hM hP ev evProper k)
      (by
        rw [rationalEquivalenceSubspace_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, ν, f, rfl⟩
        exact principal_divisor_pushforward hM hP ev evProper k W hW ν f) = 0 := by
    apply (rationalEquivalenceSubspace ℂ M hM k).quot_hom_ext
    intro α
    change (rationalEquivalenceSubspace ℂ P hP k).mkQ
      (cyclePushforward hM hP ev evProper k α) = 0
    rw [hcycle0, LinearMap.zero_apply, map_zero]
  rw [hmapQ, LinearMap.zero_apply, map_zero]

end HodgeAtoms.Stack
