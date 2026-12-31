module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.single_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- A single positive component of the ordinary index Chern character on the
virtual class, tested against a residual twist. The marking sum treats all
original marks uniformly. -/
theorem qrrFlowGRRResidual (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ)
    (stable : ∀ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      β ≠ 0 ∨ 3 ≤ n+1) (α : W) (r s t : ℕ) (ht : 0 < t)
    (sp : Finset (effectiveNumericalCurveClasses F.over.hom ×
      effectiveNumericalCurveClasses F.over.hom))
    (hsp : ∀ x, x ∈ sp ↔ x.1 + x.2 = d) :
    let D := TopologicalSpace.dim F.over.left
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    let b := (Fin.snoc (α := fun _ => ℕ) k q)
    let a := (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))
    (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        let L := stableMapIndexChernCharacterTotal (n+1) β
          ((normalChartEtaleModule F.scheme).obj (V α).obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) t
        qrrFlowVirtualPairing F (n+1) β b a (s+t)
          ((qrrFlowTwistingOperationTotal (n+1) β W hW V (s)).coeff r).val
          (L (virtualFundamentalClass F (n+1) β).classes)) =
    ∑ z : Fin (t+2),
      let j := z.val
      let l := t + 1 - j
      let P := fun n d k a => (((C n d k) a).coeff r).coeff (s)
      if l ≤ D then
        ((bernoulli j : ℂ) / (j.factorial : ℂ)) *
            (P (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
                (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l)
                  (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))) -
              (∑ i : Fin (n+1), if 1 ≤ b i + j then
                P (n+1) d (Function.update b i (b i + j - 1))
                  (Function.update a i (bundleChernCharacter F (V α) l * a i)) else 0) +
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
                      if u ≤ r ∧ v ≤ s then
                        ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
                          ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
                            ((A.coeff i).coeff h) * ((B.coeff (r-u-i)).coeff (s-v-h))
                      else 0)
      else 0 := by
  classical
  intro D C b a
  refine (Finset.sum_congr rfl (fun β hβ => qrrFlowGRRSingleDegree F hW V φ deg hφ n d w k o q
    β hβ (stable β hβ) α r s t ht sp hsp)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  by_cases hl : t + 1 - z.val ≤ D
  · simp only [show t+1-z.val ≤ TopologicalSpace.dim F.over.left from hl, hl, ite_true]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine congrArg (((bernoulli z.val : ℂ) / (z.val.factorial : ℂ)) * ·) (congrArg₂ (· + ·)
      (qrrFlowGRRMarkingSum F (n+1) d hW V r s (V α) (t+1-z.val) a b z.val) ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dd hdd => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.smul_sum, Finset.sum_comm]
    refine congrArg (((-1 : ℤ)^m) • ·) (Finset.sum_congr rfl fun S _ => ?_)
    let y := qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s (t+1-z.val) m (z.val-2-m) S
    refine (qrrFlowGRRSupportedSum (representedStableMapHomologyClasses_finite F d).toFinset
      (representedStableMapHomologyClasses_finite F dd.1).toFinset
      (representedStableMapHomologyClasses_finite F dd.2).toFinset
      (fun δ γ => (δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2))
      (fun _ => y) y (fun _ _ _ _ _ _ => rfl) ?_).trans
      (qrrFlowGRRBranchSum F hW V φ deg n w k o q α r s (t+1-z.val) m (z.val-2-m) S dd)
    intro δ hδ γ hγ h
    apply qrrFlowGRRBoundarySupported F hW V φ deg hφ n w k o q α r s (t+1-z.val) m (z.val-2-m)
      S δ γ dd.1 dd.2 hδ hγ
    rwa [(hsp dd).mp hdd]
  · simp only [show ¬ t+1-z.val ≤ TopologicalSpace.dim F.over.left from hl, hl,
      ite_false, Finset.sum_const_zero]

end HodgeAtoms
