module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.homogeneous_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_comparison
public import Mathlib.Analysis.Complex.Basic

public section
open scoped BigOperators DirectSum TensorProduct Classical
namespace HodgeAtoms

/-- Transport the comparison pairing through the change of weight algebra
and the identification of the frame with the base and centre indices. -/
theorem finiteSlice_weight_pairing
    {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {MT MX MC : ℕ → Type}
    [∀ i, AddCommGroup (MT i)] [∀ i, Module ℂ (MT i)]
    [∀ i, AddCommGroup (MX i)] [∀ i, Module ℂ (MX i)]
    [∀ i, AddCommGroup (MC i)] [∀ i, Module ℂ (MC i)]
    {K IX IZ Jc : Type} [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Jc]
    (P_T : LinearMap.BilinForm ℂ (⨁ n, MT n))
    (P_X : LinearMap.BilinForm ℂ (⨁ n, MX n))
    (P_C : LinearMap.BilinForm ℂ (⨁ n, MC n))
    (bT : K → ⨁ n, MT n) (degT : K → ℕ)
    (hbT : ∀ i, ∃ α : MT (degT i), bT i = DirectSum.of MT (degT i) α)
    (bX : IX → ⨁ n, MX n) (degX : IX → ℕ)
    (hbX : ∀ i, ∃ α : MX (degX i), bX i = DirectSum.of MX (degX i) α)
    (bZ : IZ → ⨁ n, MC n) (degZ : IZ → ℕ)
    (hbZ : ∀ i, ∃ α : MC (degZ i), bZ i = DirectSum.of MC (degZ i) α)
    (e : A ≃ₐ[ℂ] B) (ι : (IX ⊕ (Jc × IZ)) ≃ K)
    (zA pA : A →ₗ[ℂ] A) (zB pB : B →ₗ[ℂ] B)
    (hσz : ∀ x, e (zA x) = zB (e x)) (hσp : ∀ x, e (pA x) = pB (e x))
    (Ψ : Module.End A ((IX ⊕ (Jc × IZ)) → A)) (ψ : K → K → B)
    (hψ : ∀ i k, ψ (ι i) (ι k) = e (Ψ (Pi.basisFun A _ k) i)) :
    let L := IX ⊕ (Jc × IZ)
    let pT := gradedPairingExtension P_T zA pA
    let pX := gradedPairingExtension P_X zA pA
    let pZ := gradedPairingExtension P_C zA pA
    let asBlowup (f : L → A) := ∑ i, bT (ι i) ⊗ₜ[ℂ] f i
    let asBase (f : L → A) := ∑ i, bX i ⊗ₜ[ℂ] f (.inl i)
    let asCenter (f : L → A) (j : Jc) := ∑ i, bZ i ⊗ₜ[ℂ] f (.inr (j,i))
    (∀ f g, pT (asBlowup f) (asBlowup g) =
      pX (asBase (Ψ f)) (asBase (Ψ g)) + ∑ j, pZ (asCenter (Ψ f) j) (asCenter (Ψ g) j)) →
    finiteSlicePullbackIsometry bT bX bZ (fun i k => ψ (ι (.inl i)) k)
      (fun j i k => ψ (ι (.inr (j,i))) k)
      (gradedPairingExtension P_T zB pB)
      (gradedPairingExtension P_X zB pB)
      (gradedPairingExtension P_C zB pB) := by
  intro L pT pX pZ asBlowup asBase asCenter h
  have pair {M : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
      {J : Type} [Fintype J] (P : LinearMap.BilinForm ℂ (⨁ n, M n)) (b : J → ⨁ n, M n)
      (d : J → ℕ) (hb : ∀ i, ∃ α : M (d i), b i = DirectSum.of M (d i) α)
      (s t : J → A) :
      e (gradedPairingExtension P zA pA (∑ i, b i ⊗ₜ[ℂ] s i) (∑ i, b i ⊗ₜ[ℂ] t i)) =
        gradedPairingExtension P zB pB (∑ i, b i ⊗ₜ[ℂ] e (s i)) (∑ i, b i ⊗ₜ[ℂ] e (t i)) := by
    rw [gradedPairingExtension_sum P zA pA b d hb, gradedPairingExtension_sum P zB pB b d hb]
    simp only [map_sum, map_smul, map_mul, hσz, apply_ite e, hσp]
  apply (finiteSlicePullbackIsometry_iff _ _ _ _ _ _ _ _).mpr
  intro source base center s t
  let f (s : K → B) (k : L) := e.symm (s (ι k))
  have hc (s : K → B) (i : L) : e (Ψ (f s) i) = ∑ k, s k * ψ (ι i) k := by
    rw [BlowupCoefficientRings.end_apply_eq_sum, ← Equiv.sum_comp ι (fun k => s k * ψ (ι i) k)]
    simp only [map_sum, map_mul, f, e.apply_symm_apply, hψ]
  have ht (s : K → B) : ∑ i, bT (ι i) ⊗ₜ[ℂ] e (f s i) = source s := by
    simp only [f, e.apply_symm_apply]
    exact Equiv.sum_comp ι (fun k => bT k ⊗ₜ[ℂ] s k)
  have eq := congrArg e (h (f s) (f t))
  dsimp only [pT, pX, pZ, asBlowup, asBase, asCenter] at eq
  rw [map_add, map_sum e, pair P_T (fun i => bT (ι i)) (fun i => degT (ι i))
    (fun i => hbT (ι i)) (f s) (f t), ht, ht] at eq
  simpa only [pair P_X bX degX hbX, pair P_C bZ degZ hbZ, hc, base, center] using eq

end HodgeAtoms
