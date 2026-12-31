module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.shared_product
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.shared_fibre
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- Maps between the reduced closures of branches and their images restrict
to the common zero scheme and its pullback along the finite model. -/
theorem regularSpecialization_sharedLift {X Y T Z : Scheme.{0}}
    {p : X ⟶ Y} {l : T ⟶ Y} [IsClosedImmersion l]
    {m : Z ⟶ X} [IsClosedImmersion m] {r : Z ⟶ T} (sq : IsPullback m r p l)
    {I J : Type} (x : J → X) (y : I → T) (q : J → I)
    (π : ∀ j, cycleComponent X (x j) ⟶ cycleComponent Y (l (y (q j))))
    (hπ : ∀ j, π j ≫ cycleComponentι Y (l (y (q j))) = cycleComponentι X (x j) ≫ p) :
    ∃ (e : ∀ i, cycleComponent Y (l (y i)) ⟶ T) (_ : ∀ i, IsClosedImmersion (e i)),
      (∀ i, e i ≫ l = cycleComponentι Y (l (y i))) ∧
      ∃ (u : ∀ j, cycleComponent X (x j) ⟶ Z) (_ : ∀ j, IsClosedImmersion (u j)),
        (∀ j, u j ≫ m = cycleComponentι X (x j)) ∧
        ∀ j, π j ≫ e (q j) = u j ≫ r := by
  have lifts (i : I) : ∃ e : cycleComponent Y (l (y i)) ⟶ T,
      e ≫ l = cycleComponentι Y (l (y i)) := by
    have h : Set.range (cycleComponentι Y (l (y i))) ⊆ Set.range l := by
      rw [range_cycleComponentι]
      exact closure_minimal (Set.singleton_subset_iff.mpr ⟨y i, rfl⟩) l.isClosedEmbedding.isClosed_range
    have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset l _ h
    exact ⟨IsClosedImmersion.lift l _ hk, IsClosedImmersion.lift_fac _ _ _⟩
  choose e he using lifts
  have comm (j : J) : cycleComponentι X (x j) ≫ p = (π j ≫ e (q j)) ≫ l := by
    rw [Category.assoc, he, hπ]
  let u := fun j => sq.lift _ _ (comm j)
  have hu (j : J) : u j ≫ m = cycleComponentι X (x j) := sq.lift_fst _ _ _
  refine ⟨e, fun i => ?_, he, u, fun j => ?_, hu, fun j => (sq.lift_snd _ _ (comm j)).symm⟩
  · have : IsClosedImmersion (e i ≫ l) := by rw [he]; infer_instance
    exact IsClosedImmersion.of_comp _ l
  · have : IsClosedImmersion (u j ≫ m) := by rw [hu]; infer_instance
    exact IsClosedImmersion.of_comp _ m

end HodgeAtoms.Stack
