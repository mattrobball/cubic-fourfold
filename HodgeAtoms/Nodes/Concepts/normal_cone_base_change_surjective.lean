module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_homogeneous
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Equations of the centre after arbitrary base change are generated in
degree one by the images of the old equations. -/
@[blueprint "normal_cone_base_change_surjective"]
theorem normalConeBaseChangeSurjective {R : Type*} [CommRing R] (A : Type*) [CommRing A]
    [Algebra R A] (I : Ideal R) : Function.Surjective (normalConeBaseChangeAlgebra A I) := by
  let J := I.map (algebraMap R A)
  let generators (i : I) := algebraMap R A (i : R)
  have mem (i : I) : generators i ∈ J := Ideal.mem_map_of_mem _ i.property
  have span : J ≤ Ideal.span (Set.range generators) := by
    apply Ideal.map_le_of_le_comap
    intro x hx
    exact Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩
  intro z
  obtain ⟨p, rfl⟩ := Ideal.AssociatedGraded.mvPolynomialHom_surjective mem span z
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a ⊗ₜ[R] Ideal.AssociatedGraded.mk I 0 ⟨1, I.mem_pow_zero 1⟩, ?_⟩
    rw [normalConeBaseChangeHomogeneous]
    simp [J, Ideal.AssociatedGraded.mk_zero, Ideal.AssociatedGraded.mvPolynomialHom_def, Algebra.smul_def]
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨x, hx⟩ := hp
    let c : ↥(I ^ 1) := ⟨i, by simp⟩
    refine ⟨x * (1 ⊗ₜ[R] Ideal.AssociatedGraded.mk I 1 c), ?_⟩
    rw [map_mul, hx, map_mul, Ideal.AssociatedGraded.mvPolynomialHom_X,
      normalConeBaseChangeHomogeneous, one_smul]

end HodgeAtoms
