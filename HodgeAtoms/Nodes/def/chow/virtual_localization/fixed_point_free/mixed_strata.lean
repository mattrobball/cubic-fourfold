module

public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.mixed_below_rank
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- Vanishing below the representation dimension descends along finite covers of strata.
The index may for example be a closed invariant subset of an atlas, ordered by inclusion. -/
theorem rationalChow_subsingleton_of_mixed_strata
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {I : Type*} {lt : I → I → Prop} (wf : WellFounded lt)
    (P : I → StackOver S → Prop)
    (step : ∀ i Y, P i Y → IsSeparatedDMFiniteType Y → Nonempty (StackPoints Y.X) →
      ∃ (Z : ClosedSubstack Y.X) (i' : I), lt i' i ∧ P i' (Z.toStackOver Y) ∧
        ∃ (V : Over S) (p : StackOver.Hom (stackOf V) (Z.openComplement Y).1),
          IsFiniteSurjectiveSchemeCoverDMStack (Z.openComplement Y).1 V p ∧
          IsSeparatedDMFiniteType (stackOf V) ∧
          ∃ (B : StackOver S) (q : StackOver.Hom B BT),
            IsSeparatedDMFiniteType B ∧
            ∃ (b : StackOver.Hom (stackOf V) B)
              (c : StackOver.Hom (stackOf V) (stackOf a.pair.quotient)),
              IsTwoCartesian b.left c.left q.left a.classifying.left)
    (i : I) (Y : StackOver S) (h : P i Y) (hY : IsSeparatedDMFiniteType Y)
    (j : ℤ) (hj : j < a.pair.dimension) :
    Subsingleton (rationalChowGroup Y.X j) := by
  revert Y
  refine wf.induction (C := fun t => ∀ W : StackOver S, P t W →
    IsSeparatedDMFiniteType W → Subsingleton (rationalChowGroup W.X j)) i ?_
  intro i ih Y h hY
  by_cases hn : Nonempty (StackPoints Y.X)
  · obtain ⟨Z, i', hi, hZ, V, p, hp, hV, B, q, hB, b, c, hcart⟩ :=
      step i Y h hY hn
    obtain ⟨hz, hu, _, _, _, _, loc⟩ := chowLocalizationSequence Y Z hY
    have hz' : Subsingleton (rationalChowGroup (Z.toStackOver Y).X j) :=
      ih i' hi (Z.toStackOver Y) hZ hz
    obtain ⟨e, he, _, _⟩ := isTwoCartesian_equiv_twoFibreProduct a.classifying q c b hcart
    have hM : IsSeparatedDMFiniteType (a.mixed q) :=
      isSeparatedDMFiniteType_of_isFiberwiseEquiv e he hV
    have : Subsingleton (rationalChowGroup (a.mixed q).X j) :=
      rationalChow_mixed_subsingleton_of_degree_lt_dimension hB q a hM j hj
    have : Subsingleton (rationalChowGroup (stackOf V).X j) :=
      (chowProperPushforward_bijective_of_fiberwiseEquiv hV hM e he j).1.subsingleton
    have hu' : Subsingleton (rationalChowGroup (Z.openComplement Y).1.X j) :=
      (chowProperPushforward_surjective_of_finiteSurjectiveCover hu V p hp hV
        (finiteSurjectiveCover_isProper hp hV hu) j).subsingleton
    obtain ⟨_, _, _, hex, _⟩ := loc j
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := (hex x).mp (hu'.elim _ _)
    obtain ⟨y', rfl⟩ := (hex y).mp (hu'.elim _ _)
    rw [hz'.elim x' y']
  · have : IsEmpty (StackPoints Y.X) := ⟨fun x => hn ⟨x⟩⟩
    exact rationalChowGroup_subsingleton_of_isEmpty Y.X j

end HodgeAtoms.Stack
