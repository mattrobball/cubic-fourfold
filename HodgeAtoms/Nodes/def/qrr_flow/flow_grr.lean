module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

import HodgeAtoms.Nodes.«def».qrr_flow.grr.weight
import HodgeAtoms.Nodes.«def».qrr_flow.grr.coeff
import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- For the numerical flow correlators with a distinguished last marking, in nonzero degree or with at least three markings, the u derivative is given for sufficiently large cutoff by the Bernoulli sum over extra markings, corrections at existing markings and ordered binary splittings with inverse twisted pairing. -/
theorem qrrFlowTwistedCorrelator_snd_grr (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) :
    let D : ℕ := TopologicalSpace.dim F.over.left
    -- the constants `c λ⁻ᵏ`
    let s : ℂ → ℕ → Polynomial (Polynomial ℂ) := fun c κ =>
      Polynomial.C (Polynomial.monomial κ c)
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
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
  classical
  intro D s C n d w k o q hs
  obtain ⟨B, hB⟩ := qrrFlowGRRTail F hW V φ deg n d w k o q
  refine ⟨B, ?_⟩
  intro N hN
  let G := qrrFlowGRRSummand F hW V φ deg n d w k o q
  suffices h : Polynomial.derivative (C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k q)
      (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (D + 1), ∑ α : W, G j l α by
    simp only [G, qrrFlowGRRSummand_eq] at h
    exact h
  apply Polynomial.ext
  intro r
  apply Polynomial.ext
  intro p
  dsimp only [C]
  rw [qrrFlowDerivativeCoeff]
  simp only [Polynomial.finsetSum_coeff]
  have hsums (j : ℕ) :
      (∑ l ∈ Finset.range (D + 1), ∑ α : W, ((G j l α).coeff r).coeff p) =
        ∑ α : W, ∑ l ∈ Finset.range (D + 1), ((G j l α).coeff r).coeff p := Finset.sum_comm
  simp_rw [hsums]
  rw [Finset.sum_comm (s := Finset.range N)]
  refine Finset.sum_congr rfl fun α _ => ?_
  refine (qrrFlowGRRWeight F hW V φ deg hφ n d w k o q hs α r p).trans ?_
  apply Finset.sum_congr_of_eq_on_inter
  · intro j _ hj
    have hbj : B ≤ j := hN.trans (Nat.le_of_not_gt (Finset.mem_range.not.mp hj))
    exact Finset.sum_eq_zero fun l _ => by rw [hB j hbj l α]; simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun l _ => qrrFlowGRRSummand_coeff F hW V φ deg n d w k o q
      j l α r p (Nat.le_of_not_gt (Finset.mem_range.not.mp hj))
  · exact fun _ _ _ => rfl

end HodgeAtoms
