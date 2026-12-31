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

import HodgeAtoms.Nodes.«def».qrr_flow.grr.residual
import HodgeAtoms.Nodes.«def».qrr_flow.grr.diagonal
import HodgeAtoms.Nodes.«def».qrr_flow.splittings
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- Numerical nodal GRR for a single weight, tested in one bidegree. -/
theorem qrrFlowGRRWeight (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ)
    (hs : d ≠ 0 ∨ 2 ≤ n) (α : W) (r p : ℕ) :
    let b := (Fin.snoc (α := fun _ => ℕ) k q)
    let a := (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))
    (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      ∑ t ∈ Finset.Icc 1 p,
        if p ≤ (gwVirtualDimension F (n+1) β - ∑ i, (b i : ℤ)).toNat then
          qrrFlowIndexPairing F (n+1) β b a p
            (PowerSeries.coeff t (flowTwistSeries (n+1) β W V α) *
              (qrrFlowTwistingOperationTotal (n+1) β W hW V (p-t)).coeff r).val
        else 0) =
    ∑ j ∈ Finset.range (p+2), ∑ l ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
      ((qrrFlowGRRSummand F hW V φ deg n d w k o q j l α).coeff r).coeff p := by
  intro b a
  obtain ⟨sp, hsp, _⟩ := qrr_exists_splittings F
  rw [qrrFlowGRRIndexSum F hW V (n+1) d b a α r p,
    qrrFlowGRRDiagonalCoeff F hW V φ deg n d w k o q α r p (sp d) (hsp d)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : 0 < t := (Finset.mem_Icc.mp ht).1
  have H := qrrFlowGRRResidual F hW V φ deg hφ n d w k o q
    (qrrFlowGRRStable F n d hs) α r (p-t) t ht' (sp d) (hsp d)
  dsimp only at H
  rw [H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [← mul_assoc, ← mul_div_assoc]
  congr 1
  congr 1
  rw [Fin.sum_univ_castSucc, sub_add_eq_sub_sub]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.update_snoc_last, Fin.snoc_update]

end HodgeAtoms
