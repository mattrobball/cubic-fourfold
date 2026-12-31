module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_fundamental
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.integral_inclusion
import HodgeAtoms.Nodes.change.dm_stack_toSpec_flat
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a cycle generator I in X, construct the correspondence
Y ← I × Y → X × Y and recover the given generator by proper pushforward. -/
theorem bigJFixed_product_generator {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (I : Stack.IntegralSubstack.IntegralClosedSubstack X) (d : ℤ)
    (hd : I.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d) :
    let A := I.W.toStackOver X
    let i := I.W.inclusionOver X
    let R := StackOver.twoFibreProduct x i
    let r := StackOver.twoFibreProductFst x i
    let f : StackOver.Hom R Y := show R.toOver ⟶ Y.toOver from r ≫ y
    ∃ (hA : IsSeparatedDMFiniteType A) (hi : IsProperMorphismDMStacks hA hX i)
      (hR : IsSeparatedDMFiniteType R),
      IsProperMorphismDMStacks hR hP r ∧ IsFlatMorphismDMStacks f.left ∧
      IsPureRelativeDimensionDMStacks f.left d.toNat ∧
      chowProperPushforward K d hA hX i hi
        (closedSubstackFundamentalChowClass A hA (ClosedSubstack.top _) d) =
        closedSubstackFundamentalChowClass X hX I.W d := by
  intro A i R r f
  have hA : IsSeparatedDMFiniteType A := closedSubstack_inherits_stack_properties X I
  have hi : IsProperMorphismDMStacks hA hX i := closedSubstack_inclusionOver_isProper hX I.W hA
  have hR := twoFibreProduct_dmFiniteType hA hX hP i x
  let s := StackOver.twoFibreProductSnd x i
  have sq : IsTwoCartesian s.left r.left i.left x.left := isTwoCartesian_snd_fst x.left i.left
  have outer : IsTwoCartesian f.left s.left Y.toBase A.toBase :=
    isTwoCartesian_paste_left (isTwoCartesian_swap prod) (isTwoCartesian_swap sq) rfl (Over.w i).symm
  obtain ⟨hf, hn⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap outer)
    (dmStack_toSpec_flat A hA.1) (dmStack_toSpec_isPureRelativeDimension K X I d.toNat hd.1)
  exact ⟨hA, hi, hR, isProperMorphismDMStacks_of_isTwoCartesian hA hX hR hP hi sq,
    hf, hn, chowProperPushforward_integral_inclusion_top hX I hA hi d hd⟩

end HodgeAtoms
