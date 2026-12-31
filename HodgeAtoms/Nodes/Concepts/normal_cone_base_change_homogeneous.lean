module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Equation lemma for `normalConeBaseChangeAlgebra`: the map sends `a ⊗ₜ[R] [x]` to
`a • [algebraMap R A x]` in degree `n`, so users compute without unfolding the construction. -/
@[blueprint "normal_cone_base_change_homogeneous"]
theorem normalConeBaseChangeHomogeneous {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) (a : A) :
    normalConeBaseChangeAlgebra A I (a ⊗ₜ[R] Ideal.AssociatedGraded.mk I n x) =
      a • Ideal.AssociatedGraded.mk (I.map (algebraMap R A)) n
        ⟨algebraMap R A (x : R), Ideal.map_mem_pow_of_le_comap _ Ideal.le_comap_map x.property⟩ := by
  change a • Ideal.AssociatedGraded.map (algebraMap R A) Ideal.le_comap_map
    (Ideal.AssociatedGraded.mk I n x) = _
  rw [Ideal.AssociatedGraded.map_mk]

end HodgeAtoms
