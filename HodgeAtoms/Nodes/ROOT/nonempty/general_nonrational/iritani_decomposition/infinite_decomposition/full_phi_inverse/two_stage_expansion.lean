module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.unit_of_reduction

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

set_option autoImplicit false

/-- Let `s : A → B` be a degree preserving homomorphism of completed filtered graded rings, `L` an
invertible matrix over `A`, `E` a matrix over `A` with entries in the first ideal, and `M` a matrix
over `B` that differs from the image of `L + E` by a matrix `D` with entries in the first ideal,
all of them degree preserving. Then `L + E` and `M` are invertible, the inverse of `L + E` is the
sum of the series `(-(L⁻¹ E)) ^ k L⁻¹`, and the inverse of `M` is the sum of the series
`(-(C D)) ^ k C`, where `C` is the image of the inverse of `L + E`. -/
theorem two_stage_expansion {A B : Type*} [Ring A] [Ring B] {Γ : Type*} [AddCommGroup Γ]
    [DecidableEq Γ] (gA : Γ → Submodule ℤ A) [GradedRing gA] (JA : ℕ → Ideal A)
    (hA : completeSeparatedFilteredGradedRing A gA JA) (hAtwo : ∀ p, (JA p).IsTwoSided)
    (gB : Γ → Submodule ℤ B) [GradedRing gB] (JB : ℕ → Ideal B)
    (hB : completeSeparatedFilteredGradedRing B gB JB) (hBtwo : ∀ p, (JB p).IsTwoSided)
    (s : A →+* B) (hs : ∀ w x, x ∈ gA w → s x ∈ gB w)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (shift : κ → Γ)
    (L E : Module.End A (κ → A)) (hLu : IsUnit L)
    (hL : ∀ i j, L (Pi.basisFun A κ j) i ∈ gA (shift j - shift i))
    (hE : ∀ i j, E (Pi.basisFun A κ j) i ∈ gA (shift j - shift i))
    (hE1 : ∀ i j, E (Pi.basisFun A κ j) i ∈ JA 1)
    (M : Module.End B (κ → B))
    (hM : ∀ i j, M (Pi.basisFun B κ j) i ∈ gB (shift j - shift i))
    (hM1 : ∀ i j, (M - matrixEndExtend s (L + E)) (Pi.basisFun B κ j) i ∈ JB 1) :
    IsUnit (L + E) ∧ IsUnit M ∧
      (∀ n i j, (Ring.inverse (L + E) - ∑ k ∈ Finset.range n,
        (-(Ring.inverse L * E)) ^ k * Ring.inverse L) (Pi.basisFun A κ j) i ∈ JA n) ∧
      ∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n,
        (-(matrixEndExtend s (Ring.inverse (L + E)) * (M - matrixEndExtend s (L + E)))) ^ k *
          matrixEndExtend s (Ring.inverse (L + E))) (Pi.basisFun B κ j) i ∈ JB n := by
  let GA : Γ → AddSubgroup (κ → A) := fun w =>
    (Submodule.pi Set.univ (fun i : κ => gA (w - shift i))).toAddSubgroup
  let GB : Γ → AddSubgroup (κ → B) := fun w =>
    (Submodule.pi Set.univ (fun i : κ => gB (w - shift i))).toAddSubgroup
  have homA : ∀ f : Module.End A (κ → A),
      (∀ i j, f (Pi.basisFun A κ j) i ∈ gA (shift j - shift i)) →
        LinearMap.IsHomogeneous f GA GA 0 := fun f hf =>
    isHomogeneous_of_matrix_entries (fun w => (gA w).toAddSubgroup) shift
      (fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := gA) ha hb) GA
      (fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩) f hf
  have homB : ∀ f : Module.End B (κ → B),
      (∀ i j, f (Pi.basisFun B κ j) i ∈ gB (shift j - shift i)) →
        LinearMap.IsHomogeneous f GB GB 0 := fun f hf =>
    isHomogeneous_of_matrix_entries (fun w => (gB w).toAddSubgroup) shift
      (fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := gB) ha hb) GB
      (fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩) f hf
  obtain ⟨hu, hexp⟩ := isUnit_add_and_expansion gA JA hA hAtwo shift GA (fun _ => rfl) L E hLu
    (homA L hL) (homA E hE) hE1
  have hXu : IsUnit (matrixEndExtend s (L + E)) :=
    isUnit_iff_exists.2 ⟨matrixEndExtend s (Ring.inverse (L + E)),
      by rw [← matrixEndExtend_mul, Ring.mul_inverse_cancel _ hu, matrixEndExtend_one],
      by rw [← matrixEndExtend_mul, Ring.inverse_mul_cancel _ hu, matrixEndExtend_one]⟩
  have hXinv : Ring.inverse (matrixEndExtend s (L + E)) =
      matrixEndExtend s (Ring.inverse (L + E)) := by
    have h1 : matrixEndExtend s (Ring.inverse (L + E)) * matrixEndExtend s (L + E) = 1 := by
      rw [← matrixEndExtend_mul, Ring.inverse_mul_cancel _ hu, matrixEndExtend_one]
    have h2 := congrArg (fun f => f * Ring.inverse (matrixEndExtend s (L + E))) h1
    rw [mul_assoc, Ring.mul_inverse_cancel _ hXu, mul_one, one_mul] at h2
    exact h2.symm
  have hX : ∀ i j, matrixEndExtend s (L + E) (Pi.basisFun B κ j) i ∈ gB (shift j - shift i) := by
    intro i j
    rw [matrixEndExtend_basis_apply]
    exact hs _ _ (add_mem (hL i j) (hE i j))
  obtain ⟨hMu, hMexp⟩ := isUnit_add_and_expansion gB JB hB hBtwo shift GB (fun _ => rfl)
    (matrixEndExtend s (L + E)) (M - matrixEndExtend s (L + E)) hXu (homB _ hX)
    (homB _ fun i j => sub_mem (hM i j) (hX i j)) hM1
  rw [add_sub_cancel] at hMu
  rw [add_sub_cancel, hXinv] at hMexp
  exact ⟨hu, hMu, hexp, hMexp⟩

end HodgeAtoms
