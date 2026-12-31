module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.product_rule
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.transport.api
import HodgeAtoms.Nodes.«def».qrr_flow.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack SchemeEtaleZariski Finset

/-- Convolve two positive flows and an inverse flow on the second
argument of a bilinear pairing satisfying the normalization identity. -/
theorem qrrFlowGRRMatchedFlow {L R M : Type*}
    [AddCommGroup L] [Module ℚ L] [AddCommGroup R] [Module ℚ R] [AddCommGroup M] [Module ℚ M]
    (K : L →ₗ[ℚ] R →ₗ[ℚ] M) (x : L) (y : R)
    (A : ℕ → Module.End ℚ L) (B N : ℕ → Module.End ℚ R) (T : ℕ → Module.End ℚ M)
    (X : ℕ → ℕ → Module.End ℚ L) (Y : ℕ → ℕ → Module.End ℚ R)
    (D : ℕ → ℕ → R) (Z : ℕ → ℕ → Module.End ℚ M)
    (hK : ∀ k, 0 < k → ∀ a b, T k (K a b) = K (A k a) b + K a (B k b) - K a (N k b))
    (hN : ∀ k, 0 < k → ∀ j t b, Y j t (N k b) = N k (Y j t b))
    (hx : ∀ r s a, ((r+1 : ℕ) : ℚ) • X (r+1) s a = ∑ k ∈ Icc 1 s, A k (X r (s-k) a))
    (hy : ∀ r s b, ((r+1 : ℕ) : ℚ) • Y (r+1) s b = ∑ k ∈ Icc 1 s, B k (Y r (s-k) b))
    (hd : ∀ r s, ((r+1 : ℕ) : ℚ) • D (r+1) s = ∑ k ∈ Icc 1 s, -N k (D r (s-k)))
    (hz : ∀ r s c, ((r+1 : ℕ) : ℚ) • Z (r+1) s c = ∑ k ∈ Icc 1 s, T k (Z r (s-k) c))
    (hx0 : ∀ h a, X 0 h a = if h = 0 then a else 0)
    (hy0 : ∀ t b, Y 0 t b = if t = 0 then b else 0)
    (hd0 : ∀ v, D 0 v = if v = 0 then y else 0)
    (hz0 : ∀ s c, Z 0 s c = if s = 0 then c else 0) (r s : ℕ) :
    Z r s (K x y) = ∑ u ∈ range (r+1), ∑ v ∈ range (s+1),
      ∑ i ∈ range (r-u+1), ∑ h ∈ range (s-v+1),
        K (X i h x) (Y (r-u-i) (s-v-h) (D u v)) := by
  refine qrrFlowGRRFlowUnique
    (fun u v i h j t => K (X i h x) (Y j t (D u v)))
    (fun k u v i h j t => -K (X i h x) (Y j t (N k (D u v))))
    (fun k u v i h j t => K (A k (X i h x)) (Y j t (D u v)))
    (fun k u v i h j t => K (X i h x) (B k (Y j t (D u v))))
    ?_ ?_ ?_ T (fun i h => Z i h (K x y)) (fun i h => hz i h _) ?_ ?_ r s
  · intro u v i h j t
    rw [← map_smul, ← map_smul, hd, map_sum, map_sum]
    exact sum_congr rfl fun k _ => by rw [map_neg, map_neg]
  · intro u v i h j t
    rw [← LinearMap.smul_apply, ← map_smul, hx, map_sum, LinearMap.sum_apply]
  · intro u v i h j t
    rw [← map_smul, hy, map_sum]
  · intro s
    rw [hz0, sum_eq_single 0]
    · simp only [hd0, ite_eq_left, Nat.sub_zero]
      rw [sum_eq_single 0]
      · simp only [hx0, hy0, ite_eq_left, Nat.sub_zero]
        split <;> simp
      · intro h _ hh
        simp [hx0, hh]
      · simp
    · intro v _ hv
      simp [hd0, hv]
    · simp
  · intro k hk u v i h j t
    rw [hK k hk, hN k hk, sub_eq_add_neg, add_comm]

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
variable {F : SmoothProjectiveComplexVariety} (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)

/-- The insertion in positive codimension k, summed over the weights. -/
def qrrFlowGRRWeightedIndex (k : ℕ) : Module.End ℚ CH[stableMapDMRealization F n β] :=
  ∑ α : W, ((-1 : ℚ) ^ k * ((k-1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
    stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule F.scheme).obj (V α).obj)
      (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k

/-- The flow equations and initial values with index insertions grouped by degree. -/
theorem qrrFlowGRRTwistEquation (hW : 0 ∉ W) :
    let X := fun r s : ℕ => ((qrrFlowTwistingOperationTotal n β W hW V s).coeff r).val
    (∀ r s a, ((r+1 : ℕ) : ℚ) • X (r+1) s a =
      ∑ k ∈ Icc 1 s, qrrFlowGRRWeightedIndex n β V k (X r (s-k) a)) ∧
    (∀ h a, X 0 h a = if h = 0 then a else 0) := by
  intro X
  constructor
  · intro r s a
    unfold X
    rw [qrrFlowGRRTwistRecurrence, sum_comm]
    simp only [qrrFlowGRRWeightedIndex, LinearMap.sum_apply, LinearMap.smul_apply]
  · intro h a
    unfold X
    rw [qrrFlowTwistingOperationTotal_coeff_zero]
    split <;> rfl

end HodgeAtoms
