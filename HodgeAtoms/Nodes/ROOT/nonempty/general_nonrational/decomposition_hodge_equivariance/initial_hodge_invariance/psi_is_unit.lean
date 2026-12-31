module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns
public import Mathlib.RingTheory.LaurentSeries

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.gaussian_leading_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.is_unit_matrix_of_leading_det
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.center_amplitude_power_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp_eq_of_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.leading_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The Laurent-series matrix `Ψ` representing the initial Fourier columns `B` and `C`
in the bases `bX` and `bZ` is a unit, by evaluating its leading block at the column orders
and applying `isUnit_matrix_of_leading_det` and `lambdaPhase_block_isUnit`. -/
theorem initialPsiIsUnit
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hBC : IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P B C)
    (Ψ : Matrix ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d))
      ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (LaurentSeries (Polynomial ℂ)))
    (hΨinl : ∀ (i : Σ d, ιX d) (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
      ((Ψ (.inl i) j).coeff k).coeff m = (bX i.1).repr (((B j k).coeff m) i.1) i.2)
    (hΨinr : ∀ (i : Σ d, ιZ d) (l : Fin (r - 1))
      (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
      ((Ψ (.inr ⟨i.1, l, i.2⟩) j).coeff k).coeff m =
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
          ((C l j k).coeff m)) i.1) i.2) :
    IsUnit Ψ := by
  let cn := masterCenterNormalData X I r hr codimension
  let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let stride : ℤ := if Even r then 1 else 2
  let s : ℤ := stride * ((r : ℤ) - 1)
  let amp : ℤ := centerAmplitudePower r hr
  have hBform := ((initialBaseColumnEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP).2 B C hBC).1
  have hCform := ((initialCenterColumnsEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP).2 B C hBC).2.1
  have hamp_eq : amp = if Even r then (r : ℤ) / 2 else (r : ℤ) :=
    centerAmplitudePower_eq r hr
  have hamp_pos : 0 < amp := by
    rw [hamp_eq]
    by_cases hE : Even r
    · rw [if_pos hE]
      obtain ⟨t, ht⟩ := hE
      omega
    · rw [if_neg hE]
      omega
  have hs_pos : 0 < s := by
    dsimp only [s, stride]
    split_ifs <;> omega
  have he_lt_s : ∀ l : Fin (r - 1), amp - stride * ((l.val + 1 : ℕ) : ℤ) < s := by
    intro l
    rw [hamp_eq]
    dsimp only [s, stride]
    by_cases hE : Even r
    · rw [if_pos hE, if_pos hE]
      omega
    · rw [if_neg hE, if_neg hE]
      omega
  -- Support and leading values of `B`.
  have hBsupp : ∀ i k, B i k ≠ 0 → 0 ≤ k ∧ s ∣ k := by
    intro i k hk
    by_contra hcond
    apply hk
    apply Polynomial.toLaurent_injective
    rw [hBform i k, if_neg hcond, map_zero]
  have hB_inl_zero : ∀ i : Σ d, ιX d,
      B (.inl i) 0 = Polynomial.C (DirectSum.of _ i.1 (bX i.1 i.2)) := by
    intro i
    apply Polynomial.toLaurent_injective
    rw [hBform (.inl i) 0]
    have hcond : (0 : ℤ) ≤ 0 ∧ s ∣ (0 : ℤ) := ⟨le_rfl, dvd_zero s⟩
    rw [if_pos hcond, Int.zero_ediv, Int.toNat_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    have hexp0 : PowerSeries.constantCoeff
        (PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
          (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k
            ((-(PowerSeries.mk fun k : ℕ =>
              LaurentPolynomial.C (P.source.primary ((-(k : ℤ)) • qExponent _) 0) *
                LaurentPolynomial.T (-1))) ^ a)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hE0 : PowerSeries.constantCoeff (iritaniBaseEulerSeries X I n r hr hrn codimension) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, iritaniBaseEulerSeries_def,
        PowerSeries.coeff_mk]
      simp
    have hraw0 : PowerSeries.constantCoeff
        (iritaniBaseEulerSeries X I n r hr hrn codimension *
          PowerSeries.C (LaurentPolynomial.C (DirectSum.of _ i.1 (bX i.1 i.2)))) =
        LaurentPolynomial.C (DirectSum.of _ i.1 (bX i.1 i.2)) := by
      rw [map_mul, hE0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_C]
    rw [Sum.elim_inl, hexp0, one_mul, hraw0, Polynomial.toLaurent_C]
  have hB_inr_zero : ∀ i : Σ d, Fin (r - 1) × ιZ d, B (.inr i) 0 = 0 := by
    intro i
    apply Polynomial.toLaurent_injective
    rw [hBform (.inr i) 0]
    have hcond : (0 : ℤ) ≤ 0 ∧ s ∣ (0 : ℤ) := ⟨le_rfl, dvd_zero s⟩
    rw [if_pos hcond, Int.zero_ediv, Int.toNat_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    change _ * PowerSeries.constantCoeff _ = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hB_inr_lt_s : ∀ (i : Σ d, Fin (r - 1) × ιZ d) (k : ℤ), k < s → B (.inr i) k = 0 := by
    intro i k hk
    by_contra hne
    obtain ⟨hk0, hdvd⟩ := hBsupp (.inr i) k hne
    have hk_ne : k ≠ 0 := fun h0 => hne (h0 ▸ hB_inr_zero i)
    have hle : s ≤ k := Int.le_of_dvd (by omega) hdvd
    omega
  -- Support and leading values of `C`.
  have hCsuppInl : ∀ (j : Fin (r - 1)) (i : Σ d, ιX d) (k : ℤ),
      C j (.inl i) k ≠ 0 → amp ≤ k := by
    intro j i k hk
    by_contra hlt
    push_neg at hlt
    apply hk
    apply Polynomial.toLaurent_injective
    rw [hCform j (.inl i) k, map_zero]
    have hcontra : ¬ (0 ≤ k - amp + stride * ((0 : ℕ) : ℤ) ∧
        stride ∣ (k - amp + stride * ((0 : ℕ) : ℤ))) := by
      rintro ⟨h1, -⟩
      simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      omega
    exact if_neg hcontra
  have hCsuppInr : ∀ (j : Fin (r - 1)) (i : Σ d, Fin (r - 1) × ιZ d) (k : ℤ),
      C j (.inr i) k ≠ 0 → amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ) ≤ k := by
    intro j i k hk
    by_contra hlt
    push_neg at hlt
    apply hk
    apply Polynomial.toLaurent_injective
    rw [hCform j (.inr i) k, map_zero]
    have hcontra : ¬ (0 ≤ k - amp + stride * ((i.2.1.val + 1 : ℕ) : ℤ) ∧
        stride ∣ (k - amp + stride * ((i.2.1.val + 1 : ℕ) : ℤ))) := by
      rintro ⟨h1, -⟩
      omega
    exact if_neg hcontra
  let cMat : Fin (r - 1) → Fin (r - 1) → ℂ := fun j l =>
    ((qAmplitude r : ℂ) * qPhase r j.val) *
      ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1))
  have hCsmul : ∀ (c : ℂ) (w : HC),
      c • (LaurentPolynomial.C w : LaurentPolynomial HC) = LaurentPolynomial.C (c • w) := by
    intro c w
    exact AddMonoidAlgebra.smul_single c (0 : ℤ) w
  have hC_inr_lead : ∀ (j' : Fin (r - 1)) (i : Σ d, Fin (r - 1) × ιZ d),
      C j' (.inr i) (amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ)) =
        Polynomial.C (cMat j' i.2.1 •
          ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of _ i.1 (bZ i.1 i.2.2))) := by
    intro j' i
    apply Polynomial.toLaurent_injective
    rw [hCform j' (.inr i) (amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ))]
    simp only [Sum.elim_inr]
    have hoffset : (amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ)) - centerAmplitudePower r hr +
        (if Even r then (1 : ℤ) else 2) * ((i.2.1.val + 1 : ℕ) : ℤ) = 0 := by
      dsimp only [amp, stride]
      ring
    simp only [hoffset]
    rw [ite_eq_left (show (0:ℤ) ≤ 0 ∧ (if Even r then (1:ℤ) else 2) ∣ 0 from ⟨le_rfl, dvd_zero _⟩),
      Int.zero_ediv, Int.toNat_zero]
    rw [PowerSeries.coeff_mk]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_zero, one_mul]
    rw [PowerSeries.coeff_mk]
    have hexp : ((0 : ℕ) : ℤ) - ((i.2.1.val + 1 : ℕ) : ℤ) = -((i.2.1.val : ℤ) + 1) := by
      push_cast; ring
    change ((qAmplitude r : ℂ) * qPhase r j'.val) •
      (masterCenterChernGaussian X I r hr codimension j'
        (HahnSeries.single (-((i.2.1.val : ℤ) + 1)) (LaurentPolynomial.C
          (((-1 : ℂ) ^ i.2.1.val) •
            ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (DirectSum.of _ i.1 (bZ i.1 i.2.2)))))).coeff
        (((0 : ℕ) : ℤ) - ((i.2.1.val + 1 : ℕ) : ℤ)) = _
    rw [hexp, masterCenterChernGaussian_def]
    dsimp only
    rw [gaussianLeadingCoeff, Polynomial.toLaurent_C]
    have hzpow : (lambdaPhase r j'.val) ^ ((i.2.1.val : ℤ) + 1) =
        (lambdaPhase r j'.val) ^ (i.2.1.val + 1) := by
      rw [show ((i.2.1.val : ℤ) + 1) = ((i.2.1.val + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hzpow, hCsmul, hCsmul, smul_smul, smul_smul]
    congr 2
    dsimp only [cMat]
    ring
  -- Pullback cancellation on `cn.2.1`.
  have hpull_cancel : ∀ x : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x) = x := by
    intro x
    apply ordinaryPullback_comp_eq_of_apply
    intro z
    let isoTCZ : TopCat.of (ComplexPoint cn.1.over) ≅ TopCat.of (ComplexPoint YZ) :=
      TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
    exact congrArg (fun f : TopCat.of (ComplexPoint YZ) ⟶ TopCat.of (ComplexPoint YZ) => f z)
      isoTCZ.inv_hom_id
  -- Define column orders `e` and complex leading block `J`.
  let e : K → ℤ := Sum.elim (fun _ => 0) (fun i => amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ))
  let J : Matrix K K ℂ := fun a b =>
    match a, b with
    | .inl i', .inl i => if i' = i then 1 else 0
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
    | .inr ⟨d', j', z'⟩, .inr ⟨d, l, z⟩ =>
        if (⟨d', z'⟩ : Σ d, ιZ d) = ⟨d, z⟩ then cMat j' l else 0
  let L : Matrix K K (Polynomial ℂ) := J.map Polynomial.C
  -- Prove `IsUnit J` via `isUnit_of_block_copies` and `lambdaPhase_block_isUnit`.
  let M : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ := Matrix.of cMat
  have hM : IsUnit M := by
    let diag : Fin (r - 1) → ℂ := fun j => (qAmplitude r : ℂ) * qPhase r j.val
    have hdiag : IsUnit (Matrix.diagonal diag) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      refine (Finset.prod_ne_zero_iff.mpr fun j _ => ?_).isUnit
      apply mul_ne_zero
      · rw [qAmplitude_def]
        have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr hr1))
      · rw [qPhase_def]
        exact Complex.exp_ne_zero _
    have hM_eq : M = Matrix.diagonal diag *
        Matrix.of (fun j l : Fin (r - 1) =>
          (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) := by
      ext j l
      rw [Matrix.diagonal_mul]
      rfl
    rw [hM_eq]
    exact hdiag.mul (lambdaPhase_block_isUnit r hr).1
  let φ : Fin (r - 1) × (Σ d, ιZ d) ≃ (Σ d, Fin (r - 1) × ιZ d) :=
    { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      left_inv := fun p => by rcases p with ⟨l, ⟨d, z⟩⟩; rfl
      right_inv := fun p => by rcases p with ⟨d, l, z⟩; rfl }
  have hJ : IsUnit J := isUnit_of_block_copies M hM φ J
    (fun i => by simp [J])
    (fun i j hij => by simp [J, hij])
    (fun _ _ => rfl)
    (fun j l ⟨d, z⟩ => by simp [J, φ, M])
    (fun j l ⟨d, z⟩ ⟨d', w⟩ hzw => by dsimp only [J, φ]; exact if_neg hzw)
  have hJdet_ne : J.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det J).mp hJ)
  have hdet : L.det = Polynomial.C J.det :=
    (RingHom.map_det (Polynomial.C : ℂ →+* Polynomial ℂ) J).symm
  -- Verify `hmin` and `hlead` for `isUnit_matrix_of_leading_det`.
  have hmin : ∀ (a j : K) (k : ℤ), k < e j → (Ψ a j).coeff k = 0 := by
    intro a j k hk
    ext m
    rw [Polynomial.coeff_zero]
    rcases a with i' | ⟨d', j', z'⟩ <;> rcases j with i | i
    · rw [hΨinl]
      have h0 : B (.inl i) k = 0 := by
        by_contra hne
        have h1 := (hBsupp (.inl i) k hne).1
        change k < 0 at hk
        omega
      simp [h0]
    · rw [hΨinl]
      have hlt : k < s := lt_trans hk (he_lt_s i.2.1)
      simp [hB_inr_lt_s i k hlt]
    · rw [hΨinr ⟨d', z'⟩ j']
      have h0 : C j' (.inl i) k = 0 := by
        by_contra hne
        have h1 := hCsuppInl j' i k hne
        change k < 0 at hk
        omega
      simp [h0]
    · rw [hΨinr ⟨d', z'⟩ j']
      have h0 : C j' (.inr i) k = 0 := by
        by_contra hne
        have h1 := hCsuppInr j' i k hne
        change k < amp - stride * ((i.2.1.val + 1 : ℕ) : ℤ) at hk
        omega
      simp [h0]
  have hlead : ∀ a j : K, (Ψ a j).coeff (e j) = L a j := by
    intro a j
    ext m
    rcases a with i' | ⟨d', j', z'⟩ <;> rcases j with i | ⟨d, l, z⟩
    · rw [hΨinl]
      change (bX i'.1).repr (((B (.inl i) 0).coeff m) i'.1) i'.2 =
        (Polynomial.C (if i' = i then (1 : ℂ) else 0)).coeff m
      rw [hB_inl_zero i]
      cases m with
      | zero =>
        simp only [Polynomial.coeff_C_zero]
        rcases i' with ⟨d', x'⟩
        rcases i with ⟨d, x⟩
        by_cases hd : d' = d
        · subst hd
          rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hx : x' = x
          · subst hx; simp
          · simp [hx, Ne.symm hx]
        · rw [DirectSum.of_eq_of_ne _ _ _ hd, map_zero, Finsupp.zero_apply]
          have hne : (⟨d', x'⟩ : Σ d, ιX d) ≠ ⟨d, x⟩ := fun h => hd (congrArg Sigma.fst h)
          rw [if_neg hne]
      | succ m =>
        rw [Polynomial.coeff_C_succ, Polynomial.coeff_C_succ, DirectSum.zero_apply, map_zero,
          Finsupp.zero_apply]
    · rw [hΨinl]
      have hlt : e (.inr ⟨d, l, z⟩) < s := he_lt_s l
      have hB0 : B (.inr ⟨d, l, z⟩) (e (.inr ⟨d, l, z⟩)) = 0 := hB_inr_lt_s _ _ hlt
      have hLJ : L (.inl i') (.inr ⟨d, l, z⟩) = Polynomial.C 0 := by
        show (J.map ⇑Polynomial.C (.inl i') (.inr ⟨d, l, z⟩)) = Polynomial.C 0
        rw [Matrix.map_apply]
      rw [hB0, hLJ]
      simp
    · rw [hΨinr ⟨d', z'⟩ j']
      have h0 : C j' (.inl i) 0 = 0 := by
        by_contra hne
        have h1 := hCsuppInl j' i 0 hne
        omega
      change (bZ d').repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        ((C j' (.inl i) 0).coeff m)) d') z' = _
      have hLJ : L (.inr ⟨d', j', z'⟩) (.inl i) = Polynomial.C 0 := by
        show (J.map ⇑Polynomial.C (.inr ⟨d', j', z'⟩) (.inl i)) = Polynomial.C 0
        rw [Matrix.map_apply]
      rw [h0, hLJ]
      simp
    · rw [hΨinr ⟨d', z'⟩ j']
      change (bZ d').repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        ((C j' (.inr ⟨d, l, z⟩) (amp - stride * ((l.val + 1 : ℕ) : ℤ))).coeff m)) d') z' =
        (Polynomial.C (if (⟨d', z'⟩ : Σ d, ιZ d) = ⟨d, z⟩ then cMat j' l else 0)).coeff m
      rw [hC_inr_lead j' ⟨d, l, z⟩]
      cases m with
      | zero =>
        simp only [Polynomial.coeff_C_zero, map_smul, hpull_cancel]
        rw [DirectSum.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
        by_cases hd : d' = d
        · subst hd
          rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hz : z' = z
          · subst hz; simp
          · simp [hz, Ne.symm hz]
        · rw [DirectSum.of_eq_of_ne _ _ _ hd, map_zero, Finsupp.zero_apply, mul_zero]
          have hne : (⟨d', z'⟩ : Σ d, ιZ d) ≠ ⟨d, z⟩ := fun h => hd (congrArg Sigma.fst h)
          rw [if_neg hne]
      | succ m =>
        rw [Polynomial.coeff_C_succ, Polynomial.coeff_C_succ, map_zero, DirectSum.zero_apply,
          map_zero, Finsupp.zero_apply]
  exact isUnit_matrix_of_leading_det Ψ e L J.det hJdet_ne hmin hlead hdet

end HodgeAtoms

