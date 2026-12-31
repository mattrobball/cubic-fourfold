module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of localization surjectivity: every basis cycle of the open complement extends to
the ambient stack. -/
@[blueprint "localization_open_basis_extends"]
theorem chowLocalizationOpenBasisExtends
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ)
    (W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
        W.dimension = WithBot.some (Int.toNat (k + (0 : ℤ)) : ℕ∞) ∧ 0 ≤ k + (0 : ℤ)}) :
    ∃ (V : {V : IntegralSubstack.IntegralClosedSubstack X //
          V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
          (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim)
          k (Finsupp.single V 1) =
        Finsupp.single W 1 := by
  classical
  let j := (Z₀.openComplement X).2
  have hk : 0 ≤ k := by simpa only [add_zero] using W.2.2
  have hindex : k - 1 + 0 + 1 = k := by omega
  have hW : W.1.dimension = if 0 ≤ k - 1 + 0 + 1 then
      ((k - 1 + 0 + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [hindex, ite_eq_left hk]
    exact W.2.1.trans (congrArg (fun i : ℤ => WithBot.some (i.toNat : ℕ∞)) (add_zero k))
  obtain ⟨V, hV, hc, hu⟩ := localizationGeneratorClosure X Z₀ hX hU hj hjdim (k - 1) W.1 hW
  rw [hindex, ite_eq_left hk] at hV
  have hl := localizationGeneratorClosureLength X Z₀ W.1 V hc
  refine ⟨⟨V, hV, hk⟩, ?_⟩
  have := inverse_image_components_finite hU hX j hj V
  let _ : Fintype {Z : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
      IsInverseImageComponent j V Z} := Fintype.ofFinite _
  let dims := flat_pullback_dimension_over_field K hU hX j hj 0 hjdim
  rw [flatPullbackCycleMap_apply hU hX j hj 0 hjdim dims k]
  simp only [Finsupp.linearCombination_single, one_smul]
  rw [flatPullbackBasisCycle_apply hU hX j hj 0 hjdim k V hV hk (dims k V hV hk)]
  rw [Finset.sum_eq_single ⟨W.1, hc⟩]
  · have h1 : Classical.choose (inverse_image_length_exists hU hX j V W.1 hc) = 1 :=
      inverse_image_length_unique j V W.1
        (Classical.choose_spec (inverse_image_length_exists hU hX j V W.1 hc)) hl
    rw [h1]
    exact congrArg (fun w => Finsupp.single w (1 : ℚ)) (Subtype.ext rfl)
  · exact fun b _ hb => (hb (Subtype.ext (hu b.1 b.2))).elim
  · simp

end HodgeAtoms.Stack
