module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.Topology.NoetherianSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.excision_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.closed_cut
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable (K : Type u) [Field K]

local notation "Test" => StackOver (Spec (CommRingCat.of K))
local notation "Graded" X => (Σ m : ℤ, rationalChowGroup (StackOver.X X) m)

/-- Uniform excision for Chow operators over an arbitrary stack with Noetherian
point space. The test stacks, unlike the target, must be separated DM and finite
type. The degree is stored alongside each class to allow degree-changing operators. -/
theorem exists_uniform_chow_annihilating_word
    (Q : StackInGroupoids.{u}) {R : Type*}
    (op : ∀ (X : Test), IsSeparatedDMFiniteType X → StackInGroupoids.Hom X.X Q →
      R → (Graded X) → Graded X)
    (flat : ∀ (X Y : Test) (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
      (hd : IsPureRelativeDimensionDMStacks f.left 0) (g : StackInGroupoids.Hom Y.X Q),
      let res : (Graded Y) → Graded X := fun x =>
        ⟨_, rationalChowFlatPullback hX hY f hf 0 hd x.1 x.2⟩
      ∀ r x, op X hX (f.left.vcomp g) r (res x) = res (op Y hY g r x))
    (proper : ∀ (X Y : Test) (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
      (g : StackInGroupoids.Hom Y.X Q),
      let push : (Graded X) → Graded Y := fun x =>
        ⟨x.1, chowProperPushforward K x.1 hX hY f hf x.2⟩
      ∀ r x, op Y hY g r (push x) = push (op X hX (f.left.vcomp g) r x)) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    NoetherianSpace (dmFiniteTypeProperStacks.points Q) →
    (∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C →
      ∃ (Z : Set (dmFiniteTypeProperStacks.points Q)) (r : R), IsClosed Z ∧ Z ⊂ C ∧
        ∀ (X : Test) (hX : IsSeparatedDMFiniteType X) (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z → ∀ x, (op X hX g r x).2 = 0) →
    ∃ w : List R, ∀ (X : Test) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q) (x : Graded X), (w.foldr (op X hX g) x).2 = 0 := by
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  intro hnoeth hgen
  let I := Σ X : Test, PSigma fun _ : IsSeparatedDMFiniteType X =>
    StackInGroupoids.Hom X.X Q
  let image : I → Set (dmFiniteTypeProperStacks.points Q) :=
    fun i => Set.range (stackPointsMap i.2.2)
  let M : I → Type _ := fun i => Graded i.1
  let vanishes : ∀ i, M i → Prop := fun _ x => x.2 = 0
  let act : ∀ i, R → M i → M i := fun i => op i.1 i.2.1 i.2.2
  suffices hw : ∃ w : List R, ∀ i x, vanishes i (w.foldr (act i) x) by
    obtain ⟨w, hw⟩ := hw
    exact ⟨w, fun X hX g => hw ⟨X, hX, g⟩⟩
  apply HodgeAtoms.exists_annihilating_word_of_noetherian_excision image M vanishes act
  · rintro ⟨X, hX, g⟩ he ⟨m, x⟩
    let _ : IsEmpty (StackPoints X.X) := ⟨fun a => he ⟨a, rfl⟩⟩
    exact (rationalChowGroup_subsingleton_of_isEmpty X.X m).elim x 0
  · rintro ⟨X, hX, g⟩ C hC
    have hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (dmFiniteTypeProperStacks.pointsTopology Q) (stackPointsMap g) := by
      obtain ⟨p, hp, h⟩ := stackPoints_map_continuous g
      have heq : p = stackPointsMap g := by
        funext x
        induction x using Quot.ind with
        | _ a =>
          exact (h a).trans (stackPointsMap_mk g a.S a.isSpecOfField a.x).symm
      rw [← heq]
      exact hp
    obtain ⟨Z, hz, hu⟩ := exists_closedSubstack_cutting_point_map X hX _ hg C hC
    obtain ⟨hZ, hU, hi, hj, hd, _⟩ := chowLocalizationSequence X Z hX
    let i := Z.inclusionOver X
    let j := (Z.openComplement X).2
    let res : (Graded X) → Graded (Z.openComplement X).1 := fun x =>
      ⟨_, rationalChowFlatPullback hU hX j hj 0 hd x.1 x.2⟩
    let push : (Graded (Z.toStackOver X)) → Graded X := fun x =>
      ⟨x.1, chowProperPushforward K x.1 hZ hX i hi x.2⟩
    refine ⟨⟨_, hU, j.left.vcomp g⟩, ⟨_, hZ, i.left.vcomp g⟩, res, push,
      ?_, ?_, flat _ _ hU hX j hj hd g, proper _ _ hZ hX i hi g, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      have he := stackPointsMap_vcomp_apply j.left g a
      exact ⟨⟨_, he.symm⟩, fun h => hu a (he ▸ h)⟩
    · rintro _ ⟨a, rfl⟩
      exact (stackPointsMap_vcomp_apply i.left g a).symm ▸ hz a
    · rintro ⟨m, x⟩ hx
      obtain ⟨y, hy⟩ := exists_chowProperPushforward_of_openComplement_eq_zero
        X Z hX hZ hU hi hj hd m x hx
      exact ⟨⟨m, y⟩, congrArg (Sigma.mk m : rationalChowGroup X.X m → Graded X) hy.symm⟩
    · rintro ⟨m, y⟩ hy
      change y = 0 at hy
      change chowProperPushforward K m hZ hX i hi y = 0
      rw [hy, map_zero]
  · intro C hc hirr
    obtain ⟨Z, r, hz, hlt, hr⟩ := hgen C hc hirr
    exact ⟨Z, r, hz, hlt, fun i => hr i.1 i.2.1 i.2.2⟩

end HodgeAtoms.Stack
