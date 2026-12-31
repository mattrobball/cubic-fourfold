module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The graded extension of a pairing on pure tensors with a homogeneous first class: the parity
involution acts on the second coefficient when the first class has odd degree. -/
theorem gradedPairingExtension_of_tmul
    {R : Type*} [CommRing R] {M : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {A : Type*} [Ring A] [Algebra R A]
    (P : LinearMap.BilinForm R (⨁ n, M n)) (ι σ : A →ₗ[R] A) (p : ℕ) (α : M p) (a : A)
    (β : ⨁ n, M n) (b : A) :
    gradedPairingExtension P ι σ (DirectSum.of M p α ⊗ₜ[R] a) (β ⊗ₜ[R] b) =
      P (DirectSum.of M p α) β • (ι a * (if Even p then b else σ b)) := by
  classical
  simp only [gradedPairingExtension, TensorProduct.lift.tmul, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]

/-- Coefficient substitution commutes with the graded extension of a pairing when it
commutes with the first-argument involution and coefficient parity. The latter gives
the Koszul sign on the second coefficient for an odd first cohomology class. -/
theorem gradedPairingExtension_specialize
    {R : Type*} [CommRing R] {M : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (P : LinearMap.BilinForm R (⨁ n, M n)) (φ : A →ₐ[R] B)
    (ιA σA : A →ₗ[R] A) (ιB σB : B →ₗ[R] B)
    (hι : ∀ a, φ (ιA a) = ιB (φ a)) (hσ : ∀ a, φ (σA a) = σB (φ a))
    (x y : (⨁ n, M n) ⊗[R] A) :
    φ (gradedPairingExtension P ιA σA x y) =
      gradedPairingExtension P ιB σB
        (φ.toLinearMap.lTensor _ x) (φ.toLinearMap.lTensor _ y) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | tmul u a =>
    induction u using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp [TensorProduct.add_tmul, hu, hv]
    | of i u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp [hy, hy']
      | tmul v b =>
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, gradedPairingExtension,
          TensorProduct.lift.tmul, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
          LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp [hι, hσ]

end HodgeAtoms
