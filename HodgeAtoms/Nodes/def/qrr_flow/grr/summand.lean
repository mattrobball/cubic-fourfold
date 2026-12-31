module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- A single Bernoulli summand, indexed by Todd order, bundle degree and weight. -/
noncomputable def qrrFlowGRRSummand (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) (j l : ℕ) (α : W) :
    Polynomial (Polynomial ℂ) :=
    let D : ℕ := TopologicalSpace.dim F.over.left
    -- the constants `c λ⁻ᵏ`
    let s : ℂ → ℕ → Polynomial (Polynomial ℂ) := fun c κ =>
      Polynomial.C (Polynomial.monomial κ c)
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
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
                            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))))

end HodgeAtoms
