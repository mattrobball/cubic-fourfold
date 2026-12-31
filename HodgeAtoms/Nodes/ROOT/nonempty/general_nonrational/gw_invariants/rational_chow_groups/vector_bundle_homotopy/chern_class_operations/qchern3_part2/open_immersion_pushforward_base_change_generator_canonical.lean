module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.drop_dimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generator case of flat base change for the canonical 2-fibre product
square: for an integral closed substack `W` of `X` of dimension `k`, the flat
pullback along `g` of the proper pushforward of `[W]` along `p` equals the
proper pushforward along the second projection of the flat pullback of `[W]`
along the first projection. -/
@[blueprint "open_immersion_pushforward_base_change_generator_canonical"]
theorem openImmersionPushforwardBaseChange_generatorCanonical
    {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (hg' : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst p g).left)
    (hg'n : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst p g).left n)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ)
    (w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    (flatPullbackCycleMap hY' hY g hg n hgn
        (flat_pullback_dimension_over_field K hY' hY g hg n hgn) k)
      ((cyclePushforward hX hY p hp k) (Finsupp.single w 1)) =
    (cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp' (k + (n : ℤ)))
      ((flatPullbackCycleMap hX' hX (StackOver.twoFibreProductFst p g) hg' n hg'n
        (flat_pullback_dimension_over_field K hX' hX (StackOver.twoFibreProductFst p g) hg' n hg'n) k)
        (Finsupp.single w 1)) := by
  classical
  obtain ⟨W, hW, hk⟩ := w
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)
  · have hpush : cyclePushforward hX hY p hp k (Finsupp.single ⟨W, hW, hk⟩ 1) =
        Finsupp.single ⟨V, hV, hk⟩
          ((cyclePushforward hX hY p hp k (Finsupp.single ⟨W, hW, hk⟩ 1)) ⟨V, hV, hk⟩) := by
      rw [cyclePushforward_eq, Finsupp.linearCombination_single, one_smul,
        dif_pos ⟨hV, hk⟩, Finsupp.single_eq_same]
    apply Finsupp.ext
    intro T
    have hcoef := flatProperBaseChangeCoefficient hX hY hY' p hp g hg n hgn
      (StackOver.twoFibreProductFst p g) rfl hg' hg'n hX' hp' k W hW hk hV T
    dsimp only at hcoef
    rw [hpush, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, hcoef]
  · have hpush : cyclePushforward hX hY p hp k (Finsupp.single ⟨W, hW, hk⟩ 1) = 0 := by
      rw [cyclePushforward_eq, Finsupp.linearCombination_single, one_smul,
        dif_neg (fun hd => hV hd.1)]
    rw [hpush, map_zero]
    exact (flatProperBaseChangeDropDimension hX hY hY' p hp g hg n hgn
      (StackOver.twoFibreProductFst p g) rfl hg' hg'n hX' hp' k W hW hk
      (fun h => hV (by rw [h, hW]))).symm

end HodgeAtoms.Stack
