module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.support
import HodgeAtoms.Nodes.«def».qrr_flow.grr.reindex
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_coeff
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- The positive inverse degrees in the numerical GRR sum, with the two branch
coefficients and the inverse twisting contribution separated. -/
theorem qrrFlowGRRDiagonalCoeff (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) (α : W) (r p : ℕ)
    (sp : Finset (effectiveNumericalCurveClasses F.over.hom ×
      effectiveNumericalCurveClasses F.over.hom))
    (hsp : ∀ x, x ∈ sp ↔ x.1 + x.2 = d) :
    let D := TopologicalSpace.dim F.over.left
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    ∑ j ∈ Finset.range (p+2), ∑ l ∈ Finset.range (D+1),
      ((qrrFlowGRRSummand F hW V φ deg n d w k o q j l α).coeff r).coeff p =
    ∑ t ∈ Finset.Icc 1 p, ∑ z : Fin (t+2),
      let j := z.val
      let l := t + 1 - j
      let P := fun n d k a => (((C n d k) a).coeff r).coeff (p-t)
      if l ≤ D then
        (twistParameter α t * (bernoulli j : ℂ) / (j.factorial : ℂ)) *
            (P (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
                (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l)
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) -
              (∑ r : Fin n, if 1 ≤ k r + j then
                P (n + 1) d (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q)
                  (Fin.snoc (α := fun _ => CohomologyRing F)
                    (Function.update (fun i => φ (w i)) r
                      (bundleChernCharacter F (V α) l * φ (w r))) (φ o)) else 0) -
              (if 1 ≤ q + j then
                P (n + 1) d (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i))
                    (bundleChernCharacter F (V α) l * φ o)) else 0) +
              ∑ dd ∈ sp, ∑ m ∈ Finset.range (j - 1), (-1 : ℤ) ^ m • ∑ S : Finset (Fin n),
                  (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
                  ∑ e : I, (-1 : ℤ) ^ deg e •
                    let A := C (S.card + 1) dd.1
                      (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
                      (Fin.snoc (α := fun _ => CohomologyRing F)
                        (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e))
                    ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
                      let B := C (Sᶜ.card + 2) dd.2
                        (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (Fin.snoc (α := fun _ => ℕ)
                          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
                        (Fin.cons (α := fun _ => CohomologyRing F)
                          (bundleChernCharacter F (V α) l *
                            (((twistExponent F V) ^ u).coeff v * dualVectors F φ e))
                          (Fin.snoc (α := fun _ => CohomologyRing F)
                            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))
                      if u ≤ r ∧ v ≤ p-t then
                        ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
                          ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (p-t-v+1),
                            ((A.coeff i).coeff h) * ((B.coeff (r-u-i)).coeff (p-t-v-h))
                      else 0)
      else 0 := by
  intro D C
  rw [qrrFlowGRRReindex p D _ (fun j l => qrrFlowGRRSupport F hW V φ deg n d w k o q j l α r p)]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun z _ => ?_
  have ht' := Finset.mem_Icc.mp ht
  have hz : t + 1 - z.val + z.val - 1 = t := by omega
  have hsp' : {x : effectiveNumericalCurveClasses F.over.hom ×
      effectiveNumericalCurveClasses F.over.hom | x.1 + x.2 = d} = ↑sp :=
    Set.ext fun x => (hsp x).symm
  have hshift (c : ℂ) (A : Polynomial ℂ) :
      (Polynomial.monomial t c * A).coeff p = c * A.coeff (p-t) := by
    simpa only [Nat.sub_add_cancel ht'.2] using Polynomial.coeff_monomial_mul A t (p-t) c
  dsimp only
  refine if_congr Iff.rfl ?_ rfl
  · rw [qrrFlowGRRSummand_eq]
    dsimp only
    rw [hz, Polynomial.coeff_C_mul, hshift, hsp', finsum_mem_coe_finset]
    refine congrArg (fun y : ℂ => (twistParameter α t * (bernoulli z.val : ℂ) / (z.val.factorial : ℂ)) * y) ?_
    simp only [C, D, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul, apply_ite (fun f : Polynomial (Polynomial ℂ) => f.coeff r),
      apply_ite (fun f : Polynomial ℂ => f.coeff (p-t)), Polynomial.coeff_zero,
      Finset.mul_sum, qrrFlowGRRBoundaryCoeff]

end HodgeAtoms
