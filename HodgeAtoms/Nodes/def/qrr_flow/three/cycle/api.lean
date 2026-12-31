module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.api

public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair

public import HodgeAtoms.Nodes.«def».qrr_flow.three.cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- A single weighted Chern insertion at degree zero acts at the last marking. -/
theorem qrrFlowZero_pairing (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a : Fin 3 → CohomologyRing F) (j : ℕ) (hj : j ≤ TopologicalSpace.dim F.over.left)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 j) (α : W)
    (A : flowTwistAlgebra 3 0 W V)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (s : ℕ)
    (hs : ∀ x t, (E.pullback x).rank t = s) (hV : ∀ x, (V α).rank x = s)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj (V α).obj) :
    qrrFlowIndexPairing F 3 0 0 a j
      (PowerSeries.coeff k (flowTwistSeries 3 0 W V α) *
        A).val =
      twistParameter α k * qrrFlowIndexPairing F 3 0 0
        ![a 0, a 1, a 2 * bundleChernCharacter F (V α) k] (j-k)
        A.val := by
  have hkp := (Finset.mem_Icc.mp hk).1
  have hkj := (Finset.mem_Icc.mp hk).2
  let L := stableMapIndexChernCharacterTotal 3 0
    ((normalChartEtaleModule F.scheme).obj (V α).obj)
    (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k
  let t := (-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k
  have ht : (t : ℂ) = twistParameter α k := by
    simp [t, twistParameter, show k ≠ 0 by omega, inv_pow]
  have he : (PowerSeries.coeff k (flowTwistSeries 3 0 W V α) * A).val = t • (L * A.val) := by
    rw [flowTwistSeries, PowerSeries.coeff_mk, ite_eq_right (show k ≠ 0 by omega),
      ← smul_mul_assoc]
    rfl
  rw [he, map_smul, Rat.smul_def, ht]
  congr 1
  let m := gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ) - ((j-k : ℕ) : ℤ)
  have hm : gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ) - (j : ℤ) =
      m - (k : ℤ) := by unfold m; omega
  unfold qrrFlowIndexPairing
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, L]
  rw [hm, qrrFlowZero_component F 3 (V α) k m,
    qrrFlowZero_evalPush F 3 2 (V α) E s hs e]
  exact qrrFlowThreeChernPairing F (V α) k hkp (hkj.trans hj) E s hs hV e a m _ _

end HodgeAtoms
