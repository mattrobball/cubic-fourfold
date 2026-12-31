module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.qrr_correlator_flow

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms.QRR

/-- The twisted correlators vanish for large total `ψ`-power, for insertions of odd total degree and
in the unstable range of degree zero. -/
theorem twistedCorrelators_facts (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) :
    (∀ n d, ∃ B, ∀ a k, B < ∑ i, k i → twistedCorrelators F hW V n d a k = 0) ∧
    (∀ n d (w : Fin n → I) k, Odd (∑ i, deg (w i)) →
      twistedCorrelators F hW V n d (fun i => φ (w i)) k = 0) ∧
    ∀ n a k, n ≤ 2 → twistedCorrelators F hW V n 0 a k = 0 := by
  obtain ⟨C, hC01, hCB, hCp, _, h02, _⟩ := qrrCorrelatorFlow F hW V φ deg hφ
  refine ⟨fun n d => ?_, fun n d w k h => ?_, fun n a k h => ?_⟩
  · obtain ⟨B, hB⟩ := hCB n d
    refine ⟨B, fun a k h => ?_⟩
    rw [← (hC01 n d k a).2, hB k a h, Polynomial.eval_zero]
  · rw [← (hC01 n d k _).2, hCp n d k w h, Polynomial.eval_zero]
  · rw [← (hC01 n 0 k a).2, h02 n k a h, Polynomial.eval_zero]

/-- Finitely many bounds have a common bound. -/
theorem exists_common_bound {Γ : Type*} (S : Finset Γ) (K : ℕ) (p : ℕ → Γ → ℕ → Prop)
    (h : ∀ m d, ∃ B, ∀ B', B ≤ B' → p m d B') :
    ∃ B, ∀ B', B ≤ B' → ∀ m, m ≤ K → ∀ d ∈ S, p m d B' := by
  choose b hb using h
  refine ⟨(Finset.range (K + 1) ×ˢ S).sup fun x => b x.1 x.2, fun B' hB' m hm d hd => ?_⟩
  refine hb m d B' (le_trans ?_ hB')
  exact Finset.le_sup (f := fun x : ℕ × Γ => b x.1 x.2)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hd⟩ :
      (m, d) ∈ Finset.range (K + 1) ×ˢ S)

end HodgeAtoms.QRR
