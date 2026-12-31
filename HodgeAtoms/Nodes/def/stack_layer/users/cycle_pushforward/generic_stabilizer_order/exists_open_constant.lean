module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_count
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.descend_count
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- An integral closed substack `W` has a nonempty open subset `O` of `|W|`, with retrocompact
preimage in every scheme mapping to `W`, and a natural number `n`, such that every geometric point
of `W` lying in `O` has a finite automorphism group with exactly `n` elements. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant"]
theorem exists_open_constant_stabilizer {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) :
    ∃ (n : ℕ) (O : Set (dmFiniteTypeProperStacks.points W.W.toStack)),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) O ∧ O.Nonempty ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
          IsRetrocompact ((fun s : T => dmFiniteTypeProperStacks.pointOfScheme _ T t s) ⁻¹' O)) ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (w : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
          (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩) ∈ O →
            Finite (Aut w) ∧ Nat.card (Aut w) = n := by
  classical
  -- the geometric stabilizer count on each scheme chart, chosen once for all `(T, y)`
  have hc := fun (T : Scheme.{u}) (y : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) =>
    exists_inertia_count X W T y
  let d : ∀ T : Scheme.{u}, W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩ → T → ℕ :=
    fun T y => (hc T y).choose
  have hd₁ := fun T y => (hc T y).choose_spec.1
  have hd₂ := fun T y => (hc T y).choose_spec.2
  -- it descends to the point space `|W|`
  obtain ⟨c, hcd, hgeom⟩ := Stack.exists_descended_count W.W.toStack d
    (fun T y K _ _ g => hd₁ T y K g)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) :=
    W.irreducible.toNonempty
  have hex : ∃ k : ℕ, ∃ p : StackPoints W.W.toStack, c p = k :=
    ⟨c (Classical.arbitrary (dmFiniteTypeProperStacks.points W.W.toStack)), _, rfl⟩
  have hn_min : ∀ p : StackPoints W.W.toStack, Nat.find hex ≤ c p :=
    fun p => Nat.find_min' hex ⟨p, rfl⟩
  -- preimages of sublevel sets in scheme charts
  have hpre : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (n : ℕ),
      (fun s : T => dmFiniteTypeProperStacks.pointOfScheme _ T t s) ⁻¹' {p | c p ≤ n} =
        {s : T | d T ((t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) s ≤ n} := by
    intro T t n
    ext s
    exact iff_of_eq (congrArg (· ≤ n) (hcd T _ s))
  refine ⟨Nat.find hex, {p | c p ≤ Nat.find hex}, ?_, ?_, ?_, ?_⟩
  · show @IsOpen (StackPoints W.W.toStack)
      (⨆ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
        TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance)
      {p : StackPoints W.W.toStack | c p ≤ Nat.find hex}
    refine isOpen_iSup_iff.2 fun T => isOpen_iSup_iff.2 fun t => ?_
    rw [isOpen_coinduced]
    exact hpre T t (Nat.find hex) ▸ (hd₂ T _ (Nat.find hex)).1
  · obtain ⟨p, hp⟩ := Nat.find_spec hex
    exact ⟨p, hp.le⟩
  · intro T t
    rw [hpre T t (Nat.find hex)]
    exact (hd₂ T _ (Nat.find hex)).2
  · intro K _ _ w hw
    obtain ⟨hfin, hcard⟩ := hgeom K w
    exact ⟨hfin, hcard.trans (le_antisymm hw (hn_min _))⟩

end HodgeAtoms.Stack.IntegralSubstack
