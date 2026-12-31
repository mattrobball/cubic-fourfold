module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.qrr_correlator_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import Mathlib.Tactic.NoncommRing

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
  (V : W → FiniteLocallyFreeSheaf F.scheme)
  {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
  (deg : I → ℕ)

/-- The output series of the correlators twisted by `V` with a last insertion, in the coordinate
`b` and at the last power `q` of `ψ`. -/
noncomputable def twistedOutput (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom)
    (w : Fin n → I) (k : Fin n → ℕ) (q : ℕ) (b : I) : Polynomial ℂ :=
  ∑ e, (-1) ^ deg e * ((∑ j ∈ Finset.range ((twistCohomologyClass F hW V (-1)).natDegree + 1),
      Polynomial.monomial j
        (φ.repr ((twistCohomologyClass F hW V (-1)).coeff j * dualVectors F φ e) b)) *
    twistedCorrelators F hW V (n + 1) d
      (fun j => φ ((Fin.snoc (α := fun _ => I) w e : Fin (n + 1) → I) j))
      (Fin.snoc (α := fun _ => ℕ) k q))

theorem twistedOutput_def (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom)
    (w : Fin n → I) (k : Fin n → ℕ) (q : ℕ) (b : I) : twistedOutput F hW V φ deg n d w k q b =
  ∑ e, (-1) ^ deg e * ((∑ j ∈ Finset.range ((twistCohomologyClass F hW V (-1)).natDegree + 1),
      Polynomial.monomial j
        (φ.repr ((twistCohomologyClass F hW V (-1)).coeff j * dualVectors F φ e) b)) *
    twistedCorrelators F hW V (n + 1) d
      (fun j => φ ((Fin.snoc (α := fun _ => I) w e : Fin (n + 1) → I) j))
      (Fin.snoc (α := fun _ => ℕ) k q)) := by rfl

theorem twistExponent_pow_coeff_eq_zero (r i : ℕ) (hi : TopologicalSpace.dim F.over.left < i) :
    ((twistExponent F V) ^ r).coeff i = 0 :=
  cohomology_eq_zero F (2 * i) (by omega) _ (twistExponent_pow_coeff_mem F V r i)

theorem twistCohomologyClass_neg_coeff (i : ℕ) : (twistCohomologyClass F hW V (-1)).coeff i =
    ∑ r ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
      ((-1) ^ r * (r.factorial : ℂ)⁻¹ * 1 ^ r) • ((twistExponent F V) ^ r).coeff i := by
  rw [twistCohomologyClass_eq_sum F V hW, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [neg_one_smul, neg_pow, one_pow, mul_one, mul_comm ((-1 : ℂ) ^ r), mul_smul,
    Polynomial.coeff_smul]
  have hnegpow : ((-twistExponent F V) ^ r).coeff i =
      ((-1 : ℂ) ^ r) • ((twistExponent F V) ^ r).coeff i := by
    have h1 : ∀ s : ℕ, (-twistExponent F V) ^ s =
        (Polynomial.C ((-1 : CohomologyRing F) ^ s) : Polynomial (CohomologyRing F)) *
          (twistExponent F V) ^ s := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        simp only [pow_succ, ih, mul_assoc, map_mul, map_neg, map_one]
        apply congrArg (fun y => Polynomial.C ((-1 : CohomologyRing F) ^ s) * y)
        exact (mul_neg ((twistExponent F V) ^ s) (twistExponent F V)).trans
          (neg_one_mul ((twistExponent F V) ^ s * twistExponent F V)).symm
    rw [h1 r, Polynomial.coeff_C_mul]
    simp [Algebra.smul_def]
  rw [hnegpow]
  rcases neg_one_pow_eq_or ℂ r with h | h <;> simp [h, smul_smul, mul_comm]

theorem twistExponent_empty :
    twistExponent F (fun α : (∅ : Finset ℤ) => (absurd α.2 (Finset.notMem_empty α.1) :
      FiniteLocallyFreeSheaf F.scheme)) = 0 := by
  refine Polynomial.ext fun i => ?_
  by_cases hi : i ≤ TopologicalSpace.dim F.over.left
  · rw [twistExponent_coeff_le F _ (Finset.notMem_empty 0) i hi, Finset.univ_eq_empty,
      Finset.sum_empty, Polynomial.coeff_zero]
  · have h := twistExponent_pow_coeff_eq_zero F (fun α : (∅ : Finset ℤ) =>
      (absurd α.2 (Finset.notMem_empty α.1) : FiniteLocallyFreeSheaf F.scheme)) 1 i (by omega)
    rwa [pow_one] at h

theorem twistCohomologyClass_empty_coeff (T : Polynomial (CohomologyRing F)) (i : ℕ) :
    (twistCohomologyClass F (Finset.notMem_empty 0) (fun α : (∅ : Finset ℤ) =>
      (absurd α.2 (Finset.notMem_empty α.1) : FiniteLocallyFreeSheaf F.scheme)) (-1)).coeff i =
    ∑ r ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
      ((-1) ^ r * (r.factorial : ℂ)⁻¹ * 0 ^ r) • (T ^ r).coeff i := by
  rw [twistCohomologyClass_neg_coeff, twistExponent_empty]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [zero_pow hr.ne', zero_pow hr.ne', Polynomial.coeff_zero, smul_zero, mul_zero, zero_smul]

variable (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))

include hφ in
/-- The flow of the output series of the twisted correlators of `F`: they interpolate between the
untwisted ones at `u = 0` and the ones twisted by `V` at `u = 1`. -/
theorem exists_geometric_flow [DecidableEq (effectiveNumericalCurveClasses F.over.hom)]
    (sp : effectiveNumericalCurveClasses F.over.hom →
      Finset (effectiveNumericalCurveClasses F.over.hom × effectiveNumericalCurveClasses F.over.hom))
    (hsp : ∀ d x, x ∈ sp d ↔ x.1 + x.2 = d) (hsp0 : ∀ x ∈ sp 0, x = (0, 0)) :
    ∃ G : ∀ n, effectiveNumericalCurveClasses F.over.hom → (Fin n → I) → (Fin n → ℕ) → ℕ × I →
        Polynomial (Polynomial ℂ),
      (∀ n d (w : Fin n → I) (k : Fin n → ℕ) o (σ : Equiv.Perm (Fin n)),
        G n d (w ∘ σ) (k ∘ σ) o = bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • G n d w k o) ∧
      (∀ n d (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I), G n d w k o ≠ 0 →
        (Odd (oddCount fun i => (deg (w i) : ℤ)) ↔ Odd ((deg o.2 : ℕ) : ℤ))) ∧
      (∀ n d, ∃ B, ∀ w k o, B < ∑ i, k i → G n d w k o = 0) ∧
      (∀ n d w k q b, (G n d w k (q, b)).eval 1 = twistedOutput F hW V φ deg n d w k q b) ∧
      (∀ n d w k q b, (G n d w k (q, b)).eval 0 = twistedOutput F (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) φ deg n d w k q b) ∧
      ∀ (P : ℕ → I → I → Polynomial ℂ), (P = flowMatrix φ (TopologicalSpace.dim F.over.left)
          (fun (α : W) l => bundleChernCharacter F (V α) l) (fun (α : W) k => twistParameter α k)) →
        ∀ m (w : Fin m → I) (k : Fin m → ℕ) (q : ℕ) (b : I) d, ∃ N₀, ∀ M, N₀ ≤ M →
        Polynomial.derivative (G m d w k (q, b)) =
        ∑ j ∈ Finset.range M,
          (∑ μ, (∑ b', Polynomial.C (P j μ b') * Polynomial.C (Polynomial.C (φ.repr 1 b'))) *
              G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
              (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
            (∑ r, if 1 ≤ k r + j then ∑ μ, Polynomial.C (P j μ (w r)) *
              G m d (Function.update w r μ) (Function.update k r (k r + j - 1)) (q, b) else 0) -
            (if 1 ≤ q + j then ∑ b', Polynomial.C (P j b b') * G m d w k (q + j - 1, b') else 0) +
            ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' * ∑ Y : Finset (Fin m),
              (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) Y Yᶜ : ℤ) :
                Polynomial (Polynomial ℂ)) *
              ∑ μ, (∑ b', Polynomial.C (P j μ b') * G Y.card dd.1
                (fun i => w (Y.orderEmbOfFin rfl i)) (fun i => k (Y.orderEmbOfFin rfl i)) (m', b')) *
                G (Yᶜ.card + 1) dd.2
                  (Fin.cons (α := fun _ => I) μ (fun i => w (Yᶜ.orderEmbOfFin rfl i)))
                  (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Yᶜ.orderEmbOfFin rfl i)))
                  (q, b)) +
        2 * ∑ b', Polynomial.C (P 1 b b') * G m d w k (q, b') -
        if d = 0 then ∑ r : Fin m, (if m = 1 then
          (if k r = 0 ∧ q = 0 then Polynomial.C (P 0 b (w r)) else 0) else 0) else 0 := by
  obtain ⟨C, hC01, hCB, hCp, hCs, h02, h30, hflow⟩ := qrrCorrelatorFlow F hW V φ deg hφ
  have hTm := twistExponent_pow_coeff_mem F V
  have hTD := twistExponent_pow_coeff_eq_zero F V
  have hchm : ∀ (α : W) l, bundleChernCharacter F (V α) l ∈
      DirectSum.summand ℂ (cohomologyPart F) (2 * l) := fun α l => bundleChernCharacter_mem F (V α) l
  have hγ : ∀ b e, dualOutput φ (dualVectors F φ) (TopologicalSpace.dim F.over.left)
      (twistExponent F V) b e ≠ 0 → (Odd (deg b) ↔ Odd (deg e)) := fun b e h =>
    dualOutput_parity φ (dualVectors F φ) _ _ deg
      (fun r p b e h => repr_even_mul_dual φ deg hφ (hTm r p) b e h) b e h
  refine ⟨outputCorrelator deg (dualOutput φ (dualVectors F φ) (TopologicalSpace.dim F.over.left)
    (twistExponent F V)) (fun n d w k => C n d k fun i => φ (w i)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n d w k o σ => outputCorrelator_symm deg _ _
      (fun n d w k σ => hCs n d k w σ) n d w k o σ
  · exact fun n d w k o h => outputCorrelator_parity deg _ _ (fun n d w k => hCp n d k w) hγ n d w k o h
  · intro n d
    obtain ⟨B, hB⟩ := hCB (n + 1) d
    refine ⟨B, fun w k o hk => outputCorrelator_eq_zero deg _ _ n d w k o fun v => hB _ _ ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro n d w k q b
    rw [outputCorrelator_eval, twistedOutput_def]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := dualOutput_eval φ (dualVectors F φ) _ (twistExponent F V) _ hTD 1
      (twistCohomologyClass_neg_coeff F hW V) b e
    rw [Polynomial.C_1] at h
    rw [h, (hC01 _ _ _ _).2]
  · intro n d w k q b
    rw [outputCorrelator_eval, twistedOutput_def]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := dualOutput_eval φ (dualVectors F φ) _ (twistExponent F V) _ hTD 0
      (twistCohomologyClass_empty_coeff F (twistExponent F V)) b e
    rw [Polynomial.C_0] at h
    rw [h, (hC01 _ _ _ _).1]
  · rintro P rfl m w k q b d
    refine numeric_flow φ (dualVectors F φ) (cohomologyForm F) (cohomologyForm_dual φ) deg
      (TopologicalSpace.dim F.over.left) (twistExponent F V) (twistExponent_pow_eq_zero F V) hTD
      (fun r p x => cohomology_even_central F (hTm r p) x)
      (fun (α : W) l => bundleChernCharacter F (V α) l) (fun (α : W) k => twistParameter α k)
      (fun r q α l w e => cohomologyForm_mul_basis φ deg hφ
        (SetLike.mul_mem_graded (hTm r q) (SetLike.mul_mem_graded (hchm α l) (hφ w))) e)
      (fun α l x => cohomology_even_central F (hchm α l) x)
      (fun α l a b h => repr_even_mul_basis φ deg hφ (hchm α l) a b h)
      (fun l hl => twistExponent_coeff_le F V hW l hl) sp hsp0 C (fun n k a hn => h02 n k a hn)
      (fun k a => ?_) (fun n d w k o q hst => ?_) _ (fun _ _ _ _ _ => rfl) m w k q b d
    · rw [h30 k a]
      simp only [cohomologyForm_mul, lambdaConst_def]
    · obtain ⟨N₀, hN₀⟩ := hflow n d w k o q hst
      refine ⟨N₀, fun N hN => (hN₀ N hN).trans ?_⟩
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun α _ => ?_
      rw [flowCoefficient_def, lambdaConst_def]
      congr 2
      rw [← finsum_mem_coe_finset]
      refine finsum_mem_congr (Set.ext fun x => (hsp d x).symm) fun dd _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [zsmul_eq_mul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [zsmul_eq_mul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [zsmul_eq_mul, Finset.sum_product]
      push_cast
      simp only [lambdaConst_def]

end HodgeAtoms.QRR
