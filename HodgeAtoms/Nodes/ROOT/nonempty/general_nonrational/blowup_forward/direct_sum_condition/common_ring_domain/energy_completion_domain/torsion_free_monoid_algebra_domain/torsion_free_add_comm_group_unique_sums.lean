module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.AffineMonoid.UniqueSums

public section

@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain.torsion_free_add_comm_group_unique_sums"]
theorem torsionFreeAddCommGroupUniqueSums
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B,
      ∀ a ∈ A, ∀ b ∈ B, a + b = a₀ + b₀ → a = a₀ ∧ b = b₀ := by
  classical
  letI : HasUniqueDiv G := ⟨fun n hn a b h =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h⟩
  let H : AddSubgroup G := AddSubgroup.closure ((A ∪ B : Finset G) : Set G)
  let embedA : {a // a ∈ A} → H := fun a =>
    ⟨a.1, AddSubgroup.subset_closure (Finset.mem_union_left B a.2)⟩
  let embedB : {b // b ∈ B} → H := fun b =>
    ⟨b.1, AddSubgroup.subset_closure (Finset.mem_union_right A b.2)⟩
  let A' : Finset H := A.attach.image embedA
  let B' : Finset H := B.attach.image embedB
  have hA' : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨embedA ⟨a, ha⟩,
      Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach A ⟨a, ha⟩, rfl⟩⟩
  have hB' : B'.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨embedB ⟨b, hb⟩,
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach B ⟨b, hb⟩, rfl⟩⟩
  obtain ⟨aH, haH, bH, hbH, hUnique⟩ :=
    UniqueSums.uniqueAdd_of_nonempty (G := H) hA' hB'
  rcases Finset.mem_image.mp haH with ⟨a₀, _, ha₀⟩
  rcases Finset.mem_image.mp hbH with ⟨b₀, _, hb₀⟩
  refine ⟨a₀.1, a₀.2, b₀.1, b₀.2, ?_⟩
  intro a ha b hb hab
  have ha' : embedA ⟨a, ha⟩ ∈ A' :=
    Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach A ⟨a, ha⟩, rfl⟩
  have hb' : embedB ⟨b, hb⟩ ∈ B' :=
    Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach B ⟨b, hb⟩, rfl⟩
  have hsum : embedA ⟨a, ha⟩ + embedB ⟨b, hb⟩ = aH + bH := by
    apply Subtype.ext
    change a + b = (aH : G) + (bH : G)
    rw [← ha₀, ← hb₀]
    simpa [embedA, embedB] using hab
  rcases hUnique ha' hb' hsum with ⟨haEq, hbEq⟩
  constructor
  · have hEq : embedA ⟨a, ha⟩ = embedA a₀ := haEq.trans ha₀.symm
    simpa [embedA] using congrArg (fun x : H => (x : G)) hEq
  · have hEq : embedB ⟨b, hb⟩ = embedB b₀ := hbEq.trans hb₀.symm
    simpa [embedB] using congrArg (fun x : H => (x : G)) hEq
