module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public section

namespace HodgeAtoms.Stack

universe u v

/-- Two ring maps out of the associated graded ring that agree in degrees 0 and 1 agree everywhere. -/
@[blueprint "associated_graded_degree_one_ext"]
theorem associatedGradedDegreeOneExt {R : Type u} [CommRing R] (I : Ideal R) {T : Type v}
    [Semiring T] {φ ψ : I.AssociatedGraded →+* T}
    (h0 : ∀ x : ↥(I ^ 0), φ (Ideal.AssociatedGraded.mk I 0 x) = ψ (Ideal.AssociatedGraded.mk I 0 x))
    (h1 : ∀ x : ↥(I ^ 1), φ (Ideal.AssociatedGraded.mk I 1 x) = ψ (Ideal.AssociatedGraded.mk I 1 x)) :
    φ = ψ := by
  have key : ∀ (n : ℕ) (y : R) (hy : y ∈ I ^ n),
      φ (Ideal.AssociatedGraded.mk I n ⟨y, hy⟩) =
        ψ (Ideal.AssociatedGraded.mk I n ⟨y, hy⟩) := by
    intro n
    induction n with
    | zero => exact fun y hy => h0 ⟨y, hy⟩
    | succ n ih =>
      intro y hy
      have hmul : y ∈ I ^ n * I ^ 1 := by rwa [← Ideal.IsTwoSided.pow_add]
      obtain ⟨_, hkey⟩ := Submodule.mul_induction_on (M := I ^ n) (N := I ^ 1)
        (C := fun z => ∃ hz : z ∈ I ^ (n + 1),
          φ (Ideal.AssociatedGraded.mk I (n + 1) ⟨z, hz⟩) =
            ψ (Ideal.AssociatedGraded.mk I (n + 1) ⟨z, hz⟩)) hmul
        (by
          intro b hb a ha
          refine ⟨Ideal.mul_mem_pow_add hb ha, ?_⟩
          have hmk : Ideal.AssociatedGraded.mk I (n + 1)
                ⟨b * a, Ideal.mul_mem_pow_add hb ha⟩ =
              Ideal.AssociatedGraded.mk I n ⟨b, hb⟩ *
                Ideal.AssociatedGraded.mk I 1 ⟨a, ha⟩ :=
            (Ideal.AssociatedGraded.mk_mul_mk ⟨b, hb⟩ ⟨a, ha⟩).symm
          rw [hmk, map_mul, map_mul, h1, ih])
        (by
          intro x y ihx ihy
          obtain ⟨hx', ihx'⟩ := ihx
          obtain ⟨hy', ihy'⟩ := ihy
          refine ⟨add_mem hx' hy', ?_⟩
          have e : Ideal.AssociatedGraded.mk I (n + 1) ⟨x + y, add_mem hx' hy'⟩ =
              Ideal.AssociatedGraded.mk I (n + 1) ⟨x, hx'⟩ +
                Ideal.AssociatedGraded.mk I (n + 1) ⟨y, hy'⟩ := by
            rw [← map_add]
            congr 1
          rw [e, map_add, map_add, ihx', ihy'])
      exact hkey
  exact Ideal.AssociatedGraded.ringHom_ext (fun n x => key n x x.property)

end HodgeAtoms.Stack
