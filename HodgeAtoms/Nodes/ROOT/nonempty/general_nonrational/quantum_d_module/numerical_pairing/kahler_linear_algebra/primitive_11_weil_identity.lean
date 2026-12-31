module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity.real_11_unitary_diagonalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity.unitary_frame_gram_norm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity.unitary_frame_wedge_values
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Hodge-Riemann identity for primitive real `(1,1)`-forms.** For an orthogonal complex
structure on a real inner product space of dimension `2 n ≥ 4` with Kähler form `ω`, a real
two-form `a` of type `(1,1)` (`a (J u, J w) = a (u, w)`) that is primitive (`ω^(n-1) ∧ a = 0`)
satisfies `ω^(n-2) ∧ a ∧ a = -(n-2)! |a|² vol`, where `vol = ω^n / n!` and `|a|²` is the Gram norm. -/
@[blueprint "primitive_11_weil_identity"]
theorem primitive11_weilIdentity (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n) (hn2 : 2 ≤ n)
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (ha : ∀ u w, a ![J u, J w] = a ![u, w])
    (hprim : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (wedgePow (alternatingFormEquiv V 2 J.kahlerForm) (n - 1)) a = 0)
    (v : Fin (2 * (n - 2) + (2 + 2)) → V) :
    let ω := alternatingFormEquiv V 2 J.kahlerForm
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow ω (n - 2))
        (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a) v =
      -((n - 2).factorial / n.factorial * alternatingFormInner V 2 a a : ℝ) *
        wedgePow ω n (v ∘ Fin.cast (by omega)) := by
  intro ω
  obtain ⟨e, lam, he, hae⟩ := real11_unitaryDiagonalization J hJ hn a ha
  obtain ⟨h1, h2, h3⟩ := unitaryFrame_wedgeValues J hJ hn hn2 e he lam a hae
  have hgram := unitaryFrame_gramNorm J hn e he lam a hae
  -- primitivity forces `∑ λ = 0`, since `ω^n ≠ 0`
  obtain ⟨w, hw⟩ : ∃ w, wedgePow ω n w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h3 (ContinuousAlternatingMap.ext hcon)
  have hsum : ∑ j, lam j = 0 := by
    have hv := h1 (w ∘ Fin.cast (by omega))
    have hcomp : (w ∘ Fin.cast (by omega) : Fin (2 * (n - 1) + 2) → V) ∘ Fin.cast (by omega) = w := by
      funext i; simp
    rw [hcomp, hprim] at hv
    have hfac : ((n - 1).factorial / n.factorial : ℝ) ≠ 0 := by positivity
    rw [show (0 : V [⋀^Fin (2 * (n - 1) + 2)]→L[ℝ] ℝ) (w ∘ Fin.cast (by omega)) = 0 from rfl] at hv
    rcases mul_eq_zero.mp hv.symm with h | h
    · exact (mul_eq_zero.mp h).resolve_left hfac
    · exact absurd h hw
  rw [h2 v, hsum, hgram]
  ring

end HodgeAtoms
