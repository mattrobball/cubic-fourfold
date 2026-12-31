module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.loop_operator_public.qrrOperator
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopPositive
import Mathlib.RingTheory.Nilpotent.Exp

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

section Geometry

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
  (V : W → FiniteLocallyFreeSheaf F.scheme)

theorem weightChernCharacter_def (α : W) (l : ℕ) :
    weightChernCharacter F V α l = bundleChernCharacter F (V α) l := by rfl

theorem twistExponent_coeff_le (hW : 0 ∉ W) (l : ℕ) (hl : l ≤ TopologicalSpace.dim F.over.left) :
    (twistExponent F V).coeff l =
      ∑ α : W, twistParameter α l • bundleChernCharacter F (V α) l := by
  rw [twistExponent, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range _) l,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ite_eq_right fun h : (α : ℤ) = 0 => hW (h ▸ α.2)]
  rfl

theorem twistCohomologyClass_eq_sum (hW : 0 ∉ W) (ε : ℤ) :
    twistCohomologyClass F hW V ε = ∑ r ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
      ((r.factorial : ℂ)⁻¹) • (ε • twistExponent F V) ^ r := by
  have h0 : (ε • twistExponent F V) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
    rw [smul_pow, twistExponent_pow_eq_zero, smul_zero]
  exact exp_eq_complex_sum h0

variable (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)

theorem jFamily_def (hW : 0 ∉ W)
    (corr : ∀ m : ℕ, effectiveNumericalCurveClasses F.over.hom → (Fin m → CohomologyRing F) →
      (Fin m → ℕ) → Polynomial ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (t : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n) (n : ℕ) :
    jFamily F 𝒜 pos degx hW V corr φ deg t n =
      jStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos corr φ deg
        (dualVectors F φ) (twistCohomologyClass F hW V (-1)).natDegree
        (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t n) := by rfl

theorem qrrNormalizedTwist_jFunction_val (h𝒜 : IsAmple F.over.left 𝒜) (hpos : StrictMono pos)
    (hW : 0 ∉ W)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    ((qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V).jFunction φ deg hφ t).1 =
      jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1.1 := by rfl

theorem qrrNormalizedTwist_operator (h𝒜 : IsAmple F.over.left 𝒜) (hpos : StrictMono pos)
    (hW : 0 ∉ W) :
    (qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V).operator =
      qrrOperator F (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (fun α : W => (α : ℤ)) (weightChernCharacter F V) (fun α hα => hW (hα ▸ α.2))
        (fun α l => by rw [weightChernCharacter_def]; exact bundleChernCharacter_mem F (V α) l) := by
  rfl

theorem qrrOperator_apply_val {Γ : Type} [AddCommMonoid Γ] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → CohomologyRing F)
    (hweight : ∀ α, weight α ≠ 0)
    (hch : ∀ α l, ch α l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l))
    (h : loop degΓ ω degx pos (cohomologyPart F)) (n : ℕ) :
    (qrrOperator F degΓ ω degx pos weight ch hweight hch h).1 n =
      qrrStageOperator ω degx pos (CohomologyRing F) weight ch hweight n (h.1 n) := by rfl

end Geometry

section Stage

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

theorem mem_loopPositive_iff (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    (h : loop degΓ ω degx pos V) :
    h ∈ loopPositive degΓ ω degx pos V ↔ ∀ n, h.1 n ∈ loopStagePositive ω degx pos (⨁ i, V i) n :=
  Iff.rfl

/-- On elements of degree `w`, the sign operator is multiplication by the sign `(-1) ^ (q w)`. -/
theorem stageTwist_of_mem (q : ℤ) (n : ℕ) (w : ℤ) (x : Stage ω degx pos n)
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) w) :
    stageTwist degΓ ω degx pos q n x = (if Odd q ∧ Odd w then (-1 : ℤ) else 1) • x := by
  obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have h : stageTwist degΓ ω degx pos q n (Ideal.Quotient.mk (filtration ω degx pos n) y) =
      Ideal.Quotient.mk (filtration ω degx pos n) ((polyGrading degΓ degx).koszulTwist q y) := rfl
  rw [h, (polyGrading degΓ degx).koszulTwist_apply_of_mem hy, Int.cast_smul_eq_zsmul, map_zsmul]
  congr 1
  split_ifs with hq
  · rw [Int.negOnePow_odd _ (hq.1.mul hq.2)]
    rfl
  · rw [Int.negOnePow_even _ ?_]
    · rfl
    · rw [← Int.not_odd_iff_even, Int.odd_mul]
      exact hq

variable {H : Type}

theorem stageCorrelator_def [AddCommGroup H] [Module ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ)
    (t : Fin m → Stage ω degx pos n ⊗[ℂ] H) (k : Fin m → ℕ) :
    stageCorrelator degΓ ω degx pos corr φ deg n d t k =
      ∑ i : Fin m → I,
        (List.ofFn fun j : Fin m =>
          stageTwist degΓ ω degx pos (∑ l : Fin m, if l < j then (deg (i l) : ℤ) else 0) n
            ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i j))).prod *
          Polynomial.aeval (stageLambda ω degx pos n 1) (corr m d (fun j => φ (i j)) k) := by rfl

variable [Ring H] [Algebra ℂ H]

theorem loopCoeff_def (n : ℕ) (k : ℤ) (t : LoopStage ω degx pos H n) :
    loopCoeff ω degx pos n k t = LinearMap.rTensor H (HahnSeries.coeff.linearMap k) t := by rfl

variable {I : Type} [Fintype I]

theorem jTerm_def (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H n) (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) :
    jTerm degΓ ω degx pos corr φ deg φdual N c n t ⟨m, d, k, i, k₀⟩ =
      ∑ j ∈ Finset.range (N + 1),
        (HahnSeries.single (-(k₀ : ℤ) - 1) (stageLambda ω degx pos n j *
          stageTwist degΓ ω degx pos (deg i : ℤ) n
            ((((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
              Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
              stageCorrelator degΓ ω degx pos corr φ deg n d
                (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
                  (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
                (Fin.snoc (α := fun _ => ℕ) k k₀))) :
            LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (c j * φdual i) := by rfl

theorem mem_JIndex_iff (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) :
    (⟨m, d, k, i, k₀⟩ : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) ∈ JIndex Γ I ↔
      ¬ (m = 0 ∧ d = 0) ∧ ¬ (m = 1 ∧ d = 0) := Iff.rfl

theorem jStage_def (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H n) :
    jStage degΓ ω degx pos corr φ deg φdual N c n t =
      (HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : H) + t +
        ∑ᶠ a ∈ JIndex Γ I, jTerm degΓ ω degx pos corr φ deg φdual N c n t a := by rfl

end Stage

end HodgeAtoms.QRR
