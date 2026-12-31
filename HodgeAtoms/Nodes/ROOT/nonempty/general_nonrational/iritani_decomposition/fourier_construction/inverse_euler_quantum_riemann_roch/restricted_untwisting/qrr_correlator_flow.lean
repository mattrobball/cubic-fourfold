module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.«def».qrr_flow.unstable
import HodgeAtoms.Nodes.«def».qrr_flow.flow_perm
import HodgeAtoms.Nodes.«def».qrr_flow.flow_three
import HodgeAtoms.Nodes.«def».qrr_flow.flow_grr

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- The derivative of the genus-zero twisted correlators of a smooth connected projective complex
variety `F` along the scaling `c_u(V) = ∏_α exp (u ∑_k s_k^(α) ch_k(V_α))` of the normalized inverse
Euler class: there are correlators `C n d k`, polynomials in `λ⁻¹` and `u`, equal to the untwisted
correlators at `u = 0` and to the correlators twisted by `V` at `u = 1`, which vanish for large
total `ψ`-power and for insertions of odd total degree, are supersymmetric, have the classical
unstable and three-point degree-zero values, and whose `u`-derivative is given by
Grothendieck-Riemann-Roch, with the coefficient `s_(l+j-1)^(α) B_j / j!` at `ch_l(V_α) ψ^j`: a term with a new marking, a term at each marking, and the binary
splittings at the node with the inverse twisted pairing. The last marking is kept apart, and lies on
the second component of each splitting. -/
@[blueprint "qrr_correlator_flow"]
theorem qrrCorrelatorFlow (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) :
    let D : ℕ := TopologicalSpace.dim F.over.left
    -- the constants `c λ⁻ᵏ`
    let s : ℂ → ℕ → Polynomial (Polynomial ℂ) := fun c κ =>
      Polynomial.C (Polynomial.monomial κ c)
    ∃ C : ∀ n : ℕ, effectiveNumericalCurveClasses F.over.hom → (Fin n → ℕ) →
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => CohomologyRing F)
          (Polynomial (Polynomial ℂ)),
      (∀ n d k a,
        (C n d k a).eval 0 = twistedCorrelators F (Finset.notMem_empty 0)
          (fun α => absurd α.2 (Finset.notMem_empty α.1)) n d a k ∧
        (C n d k a).eval 1 = twistedCorrelators F hW V n d a k) ∧
      (∀ n d, ∃ B, ∀ k a, B < ∑ i, k i → C n d k a = 0) ∧
      (∀ n d k (w : Fin n → I), Odd (∑ i, deg (w i)) → C n d k (fun i => φ (w i)) = 0) ∧
      (∀ n d k (w : Fin n → I) (σ : Equiv.Perm (Fin n)),
        C n d (k ∘ σ) (fun i => φ (w (σ i))) =
          bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • C n d k (fun i => φ (w i))) ∧
      (∀ n k a, n ≤ 2 → C n 0 k a = 0) ∧
      (∀ k a, C 3 0 k a = if k = 0 then
        ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
          s ((r.factorial : ℂ)⁻¹ * tauCetiPoincarePairing D F.over (a 0 * a 1 * a 2)
            (((twistExponent F V) ^ r).coeff q)) q * Polynomial.X ^ r else 0) ∧
      ∀ n d (w : Fin n → I) (k : Fin n → ℕ) (o : I) (q : ℕ), (d ≠ 0 ∨ 2 ≤ n) →
        ∃ N₀, ∀ N, N₀ ≤ N →
          Polynomial.derivative (C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k q)
            (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) =
          ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (D + 1), ∑ α : W,
            s (twistParameter α (l + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ)) (l + j - 1) *
            (C (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
                (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l)
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) -
              (∑ r : Fin n, if 1 ≤ k r + j then
                C (n + 1) d (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q)
                  (Fin.snoc (α := fun _ => CohomologyRing F)
                    (Function.update (fun i => φ (w i)) r
                      (bundleChernCharacter F (V α) l * φ (w r))) (φ o)) else 0) -
              (if 1 ≤ q + j then
                C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i))
                    (bundleChernCharacter F (V α) l * φ o)) else 0) +
              ∑ᶠ dd ∈ {dd : effectiveNumericalCurveClasses F.over.hom ×
                  effectiveNumericalCurveClasses F.over.hom | dd.1 + dd.2 = d},
                ∑ m ∈ Finset.range (j - 1), (-1 : ℤ) ^ m • ∑ S : Finset (Fin n),
                  (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
                  ∑ e : I, (-1 : ℤ) ^ deg e •
                    (C (S.card + 1) dd.1
                      (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
                      (Fin.snoc (α := fun _ => CohomologyRing F)
                        (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e)) *
                    ∑ r ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1),
                      s ((-1) ^ r * (r.factorial : ℂ)⁻¹) p * Polynomial.X ^ r *
                      C (Sᶜ.card + 2) dd.2
                        (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (Fin.snoc (α := fun _ => ℕ)
                          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
                        (Fin.cons (α := fun _ => CohomologyRing F)
                          (bundleChernCharacter F (V α) l *
                            (((twistExponent F V) ^ r).coeff p * dualVectors F φ e))
                          (Fin.snoc (α := fun _ => CohomologyRing F)
                            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o))))) := by
  refine ⟨fun n d k => (qrrFlowTwistedCorrelator F W hW V n k).2 d, ?_,
    qrrFlowTwistedCorrelator_snd_bound F W hW V, ?_,
    qrrFlowTwistedCorrelator_snd_perm F hW V φ deg hφ, ?_,
    qrrFlowTwistedCorrelator_snd_three F hW V,
    qrrFlowTwistedCorrelator_snd_grr F hW V φ deg hφ⟩
  · intro n d k a
    exact ⟨qrrFlowTwistedCorrelator_snd_evalZero F W hW V n k d a,
      qrrFlowTwistedCorrelator_snd_evalOne F W hW V n k d a⟩
  · intro n d k w ho
    exact qrrFlowTwistedCorrelator_snd_eq_zero_of_odd F W hW V n d k
      (fun i => deg (w i)) (fun i => φ (w i)) (fun i => hφ (w i)) ho
  · intro n k a hn
    exact qrrFlowTwistedCorrelator_snd_unstable F W hW V n hn k a

end HodgeAtoms
