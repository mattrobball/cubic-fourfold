module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.model
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


def qrrFlowGRRBranchClass (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(F)) (b : Fin n → ℕ) : CH[stableMapDMRealization F n β] :=
  ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
    (virtualFundamentalClass F n β).classes

def qrrFlowGRRNodeCap (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(F)) (i : Fin n) (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    Module.End ℚ CH[stableMapDMRealization F n β] := by
  let M := stableMapDMRealization F n β
  let hM := stableMapDMRealization_dm F n β
  let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
  let ev := evaluationProductMorphism F n β
  let G := stackFiniteLocallyFree_pullback p E
  let hg := stackFiniteLocallyFree_pullback_rank p E r hr
  exact DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
      (stackFiniteLocallyFree_pullback ev.left G) r
      (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)

def qrrFlowGRRNodeWeight (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(F)) (i : Fin n) {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (k : ℕ) : Module.End ℚ CH[stableMapDMRealization F n β] :=
  ∑ α : W, let h := qrrFlowZero_model F (V α)
    ((-1 : ℚ)^k * ((k-1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
      qrrFlowGRRNodeCap F n β i h.choose h.choose_spec.choose h.choose_spec.choose_spec.1 k

def qrrFlowGRRNodePowers {M : Type*} [AddCommGroup M] [Module ℚ M]
    (N : ℕ → Module.End ℚ M) (y : M) : ℕ → ℕ → M
  | 0, v => if v = 0 then y else 0
  | u+1, v => ∑ k ∈ Finset.Icc 1 v, N k (qrrFlowGRRNodePowers N y u (v-k))

theorem qrrFlowGRRNodeRecurrence {M : Type*} [AddCommGroup M] [Module ℚ M]
    (N : ℕ → Module.End ℚ M) (y : M) :
    let D := fun u v => ((-1 : ℚ)^u * (u.factorial : ℚ)⁻¹) • qrrFlowGRRNodePowers N y u v
    (∀ r s, ((r+1 : ℕ) : ℚ) • D (r+1) s = ∑ k ∈ Finset.Icc 1 s, -N k (D r (s-k))) ∧
    (∀ v, D 0 v = if v = 0 then y else 0) := by
  intro D
  constructor
  · intro r s
    have e : ((r+1 : ℕ) : ℚ) * ((-1 : ℚ)^(r+1) * ((r+1).factorial : ℚ)⁻¹) =
        -((-1 : ℚ)^r * (r.factorial : ℚ)⁻¹) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hr : ((r+1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hf : (r.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    simp only [D, smul_smul, e, qrrFlowGRRNodePowers, Finset.smul_sum, neg_smul, map_smul]
  · intro v
    simp [D, qrrFlowGRRNodePowers]


theorem qrrFlowGRRBranchTest (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (b : Fin n → ℕ) (a : Fin n → CohomologyRing F) (i h : ℕ) :
    qrrFlowGRRBranchValue F hW V n β b a i h =
      qrrFlowEvaluationPairing F n β a (gwVirtualDimension F n β - (∑ t, b t : ℕ) - h)
        (((qrrFlowTwistingOperationTotal n β W hW V h).coeff i).val
          (qrrFlowGRRBranchClass F n β b)) := by
  exact qrrFlowGRRBranchValue_eq F hW V n b β a i h

end HodgeAtoms
