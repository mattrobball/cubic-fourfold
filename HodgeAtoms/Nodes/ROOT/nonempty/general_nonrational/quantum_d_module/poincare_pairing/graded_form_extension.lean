module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace HodgeAtoms

/-- A family of bilinear pairings `H_p × H_q → R`, indexed by an arbitrary type, extends
uniquely to a bilinear form on `⊕ H_k`, over a commutative semiring. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_form_extension"]
theorem graded_form_extension {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R] (H : ι → Type*)
    [∀ k, AddCommMonoid (H k)] [∀ k, Module R (H k)]
    (pair : ∀ p q : ι, H p →ₗ[R] H q →ₗ[R] R) :
    ∃ B : LinearMap.BilinForm R (DirectSum ι H),
      (∀ (p q : ι) (x : H p) (y : H q),
        B (DirectSum.of H p x) (DirectSum.of H q y) = pair p q x y) ∧
      ∀ B' : LinearMap.BilinForm R (DirectSum ι H),
        (∀ (p q : ι) (x : H p) (y : H q),
          B' (DirectSum.of H p x) (DirectSum.of H q y) = pair p q x y) → B' = B := by
  classical
  let B : LinearMap.BilinForm R (DirectSum ι H) :=
    DirectSum.toModule R ι _ fun p =>
      (DirectSum.toModule R ι _ fun q => (pair p q).flip).flip
  have hB : ∀ (p q : ι) (x : H p) (y : H q),
      B (DirectSum.of H p x) (DirectSum.of H q y) = pair p q x y := by
    intro p q x y
    simp only [B, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.flip_apply]
  refine ⟨B, hB, fun B' hB' => ?_⟩
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => ?_
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  simpa [DirectSum.lof_eq_of] using (hB' p q x y).trans (hB p q x y).symm

end HodgeAtoms
