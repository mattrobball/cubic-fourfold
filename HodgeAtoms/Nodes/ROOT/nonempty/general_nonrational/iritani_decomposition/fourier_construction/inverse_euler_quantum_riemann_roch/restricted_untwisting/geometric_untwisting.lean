module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.energy_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.admissible_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.operator_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.loop_operator
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped DirectSum TensorProduct BigOperators

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) (𝒜 : InvertibleSheaf F.over.left)
  (h𝒜 : IsAmple F.over.left 𝒜) {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos)
  (degx : J → ℤ) {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
  {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
  (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))

local notation "ωF" => energyOnEffectiveNumericalClasses F.over.hom 𝒜

/-- The effective classes that contribute on a stage. -/
theorem exists_stage_classes (n : ℕ) (h𝒜 : IsAmple F.over.left 𝒜) :
    ∃ Dn : Finset (effectiveNumericalCurveClasses F.over.hom), ∀ d, d ∈ Dn ↔ ωF d < (n : ℝ) + 1 :=
  ⟨((ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).2 ((n : ℝ) + 1)).toFinset,
    fun _ => Set.Finite.mem_toFinset _⟩

theorem stage_isSuperParity (n : ℕ) :
    IsSuperParity (stageParity (novikovDegree F) ωF degx pos n) :=
  stageParity_isSuperParity (novikovDegree F) ωF degx pos n
    (fun a b x y hx hy => qrrStage_supercomm F 𝒜 pos degx n a b x y hx hy)

include h𝒜 hφ in
/-- The nonnegative modes of the twisted J-function are those of the dilaton-shifted input. -/
theorem loopCoord_jFamily_nonneg (t : variableLoop F 𝒜 pos degx)
    (ht : t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) (n k : ℕ) (b : I) :
    loopCoord ωF degx pos φ n (k : ℤ) b
        (jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1 n) =
      loopCoord ωF degx pos φ n (k : ℤ) b (t.1 n) +
        if k = 1 then algebraMap ℂ (Stage ωF degx pos n) (φ.repr 1 b) else 0 := by
  obtain ⟨hb, hcp, hc2⟩ := twistedCorrelators_facts F hW V φ deg hφ
  obtain ⟨Dn, hDn⟩ := exists_stage_classes F 𝒜 n h𝒜
  obtain ⟨B, hB⟩ := exists_common_bound Dn (3 * (n + 1))
    (fun m d B => ∀ a k, B ≤ ∑ i, k i → twistedCorrelators F hW V (m + 1) d a k = 0)
    (fun m d => by
      obtain ⟨b, hb⟩ := hb (m + 1) d
      exact ⟨b + 1, fun B' hB' a k hk => hb a k (by omega)⟩)
  obtain ⟨hs, h0⟩ := input_coordinates F (novikovDegree F) ωF degx pos φ t ht n
  rw [jFamily_def]
  exact loopCoord_jStage_nonneg (novikovDegree F) ωF degx pos φ deg (even_novikovDegree F) n
    (stage_isSuperParity F 𝒜 pos degx n) _ hcp hc2 _ _ _ _
    (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ t.1 ht.2.1 n)
    (stageSmall ωF degx pos n) (3 * (n + 1))
    (stageSmall_prod degx pos (fun d e => map_add _ d e)
      (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1 n) hs Dn
    (fun d hd => monomial_eq_zero_of_energy ωF degx pos n d
      (not_lt.mp fun h => hd ((hDn d).mpr h))) B (hB B le_rfl) k b

include hφ in
/-- The inverse operator sends the twisted J-function at an admissible input to the untwisted
J-function at an admissible input. -/
theorem jFamily_untwisting (t : variableLoop F 𝒜 pos degx)
    (ht : t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (hweight : ∀ α : W, (α : ℤ) ≠ 0) :
    ∃ t' ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs, ∀ n,
      qrrStageOperator ωF degx pos (CohomologyRing F) (fun α : W => (α : ℤ))
          (weightChernCharacter F V) hweight n
          (jFamily F 𝒜 pos degx (Finset.notMem_empty 0)
            (fun α => absurd α.2 (Finset.notMem_empty α.1))
            (twistedCorrelators F (Finset.notMem_empty 0)
              (fun α => absurd α.2 (Finset.notMem_empty α.1))) φ deg t'.1 n) =
        jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1 n := by
  classical
  have hchm : ∀ (α : W) l, weightChernCharacter F V α l ∈
      DirectSum.summand ℂ (cohomologyPart F) (2 * l) := fun α l => by
    rw [weightChernCharacter_def]
    exact bundleChernCharacter_mem F (V α) l
  have hx2 := jFamily_mem F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t ht
  have hx0 := loopCoord_jFamily_nonneg F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t ht
  obtain ⟨x, hx⟩ : ∃ x, x = jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1 :=
    ⟨_, rfl⟩
  rw [← hx] at hx2 hx0
  obtain ⟨y, hy⟩ : ∃ y : ∀ n, LoopStage ωF degx pos (CohomologyRing F) n, y = fun n =>
    qrrStageOperator ωF degx pos (CohomologyRing F) (fun α : W => (α : ℤ))
      (fun α l => -weightChernCharacter F V α l) hweight n (x n) := ⟨_, rfl⟩
  have hyn : ∀ n, y n = ∑ r ∈ Finset.range (n + 1), ((-1) ^ r * (r.factorial : ℂ)⁻¹) •
      ((Algebra.lmul ℂ (LoopStage ωF degx pos (CohomologyRing F) n)
        (qrrExponent ωF degx pos (CohomologyRing F) (fun α : W => (α : ℤ))
          (weightChernCharacter F V) n) :
        Module.End ℂ (LoopStage ωF degx pos (CohomologyRing F) n)) ^ r) (x n) := fun n => by
    rw [hy]
    exact qrrStageOperator_neg_apply ωF degx pos (CohomologyRing F) _ _ hweight n (x n)
  have hy2 : y ∈ loopDegree (novikovDegree F) ωF degx pos (cohomologyPart F) 2 := by
    rw [mem_loopDegree_iff] at hx2 ⊢
    rw [hy]
    exact ⟨fun n => (loopTransition_qrrStageOperator ωF degx pos (CohomologyRing F) _ _ hweight n
        _).trans (congrArg _ (hx2.1 n)),
      fun n => qrrStageOperator_mem F (novikovDegree F) ωF degx pos _ _ hweight
        (fun α l => Submodule.neg_mem _ (hchm α l)) n 2 _ (hx2.2 n)⟩
  obtain ⟨t', ht', hty⟩ := exists_input F (novikovDegree F) ωF degx pos φ deg hφ y hy2 (by
    intro k a
    have h := hyn 0
    rw [zero_add, Finset.sum_range_one, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one, one_smul, Module.End.one_apply] at h
    rw [h, hx0, ht.2.2, map_zero, zero_add])
  refine ⟨t', ht', fun n => ?_⟩
  rw [← hx]
  suffices h : y n = jFamily F 𝒜 pos degx (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1))
      (twistedCorrelators F (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1))) φ deg t'.1 n by
    rw [← h, hy]
    exact qrrStageOperator_apply_neg ωF degx pos (CohomologyRing F) _ _ hweight n (x n)
  obtain ⟨sp, hsp, hsp0⟩ := exists_splittings F.over.hom 𝒜 h𝒜
  obtain ⟨G, hGs, hGp, hGB, hG1, hG0, hG⟩ := exists_geometric_flow F hW V φ deg hφ sp hsp hsp0
  obtain ⟨hb₁, hcp₁, hc2₁⟩ := twistedCorrelators_facts F hW V φ deg hφ
  obtain ⟨hb₀, hcp₀, hc2₀⟩ := twistedCorrelators_facts F (Finset.notMem_empty 0)
    (fun α => absurd α.2 (Finset.notMem_empty α.1)) φ deg hφ
  obtain ⟨Dn, hDn⟩ := exists_stage_classes F 𝒜 n h𝒜
  obtain ⟨B₁, hB₁⟩ := exists_common_bound Dn (3 * (n + 1))
    (fun m d B => ∀ a k, B ≤ ∑ i, k i → twistedCorrelators F hW V (m + 1) d a k = 0)
    (fun m d => by
      obtain ⟨b, hb⟩ := hb₁ (m + 1) d
      exact ⟨b + 1, fun B' hB' a k hk => hb a k (by omega)⟩)
  obtain ⟨B₀, hB₀⟩ := exists_common_bound Dn (3 * (n + 1))
    (fun m d B => ∀ a k, B ≤ ∑ i, k i → twistedCorrelators F (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1)) (m + 1) d a k = 0)
    (fun m d => by
      obtain ⟨b, hb⟩ := hb₀ (m + 1) d
      exact ⟨b + 1, fun B' hB' a k hk => hb a k (by omega)⟩)
  obtain ⟨B₂, hB₂⟩ := exists_common_bound Dn (3 * (n + 1) + 1)
    (fun m d B => ∀ w k o r, B ≤ k r + 1 → G m d w k o = 0)
    (fun m d => by
      obtain ⟨b, hb⟩ := hGB m d
      refine ⟨b + 2, fun B' hB' w k o r hk => hb w k o ?_⟩
      have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega)
  obtain ⟨hts, ht0⟩ := input_coordinates F (novikovDegree F) ωF degx pos φ t ht n
  obtain ⟨hts', ht0'⟩ := input_coordinates F (novikovDegree F) ωF degx pos φ t' ht' n
  rw [jFamily_def]
  exact jStage_untwisting (novikovDegree F) ωF degx pos φ deg (even_novikovDegree F)
    (fun d e => map_add _ d e) (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1 n
    (stage_isSuperParity F 𝒜 pos degx n) (twistedCorrelators F hW V) _ hcp₁ hcp₀ hc2₁ hc2₀
    (dualVectors F φ) (twistCohomologyClass F hW V (-1)).natDegree _
    (fun j => (twistCohomologyClass F hW V (-1)).coeff j) _ Dn hDn sp hsp
    (B₁ + B₀ + B₂ + 1) (by omega) (hB₁ _ (by omega)) (hB₀ _ (by omega))
    (TopologicalSpace.dim F.over.left) (fun α : W => (α : ℤ)) (weightChernCharacter F V)
    (fun α l hl => cohomology_eq_zero F (2 * l) (by omega) _ (hchm α l))
    (fun α l a b h => repr_even_mul_basis φ deg hφ (hchm α l) a b h)
    (fun b h => repr_one_parity φ deg hφ b h) _ rfl G hGs hGp (hB₂ _ (by omega))
    (fun m d w k q b => (hG1 m d w k q b).trans (twistedOutput_def _ _ _ _ _ _ _ _ _ _ _))
    (fun m d w k q b => (hG0 m d w k q b).trans (twistedOutput_def _ _ _ _ _ _ _ _ _ _ _))
    (hG _ (congrArg (fun c => flowMatrix φ (TopologicalSpace.dim F.over.left) c
      (fun (α : W) k => twistParameter α k))
      (funext fun α => funext fun l => weightChernCharacter_def F V α l)))
    (t.1 n) (t'.1 n) (x n) (y n)
    (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ t.1 ht.2.1 n)
    (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ t'.1 ht'.2.1 n)
    hts hts' ht0 ht0' (by rw [hx, jFamily_def])
    (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ x hx2 n) (hyn n)
    (hty n)

end HodgeAtoms.QRR
