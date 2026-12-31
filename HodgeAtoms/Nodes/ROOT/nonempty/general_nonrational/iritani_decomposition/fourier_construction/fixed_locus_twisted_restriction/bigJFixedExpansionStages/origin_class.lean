module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.filtration_power
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import Mathlib.LinearAlgebra.TensorProduct.Basis

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct BigOperators MonObj

namespace HodgeAtoms

open QRR

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For an equivariant big J point with ample energy, the `(0, 0)` rational class equals the
localized loop parameter `z`. -/
theorem bigJFixed_origin_eq_localizedZ
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (A : InvertibleSheaf Y.over.left) (hA : IsAmple Y.over.left A)
    {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
    (hJ : IsEquivariantBigJPoint Y A degx pos fam) :
    fam 0 0 = localizedZ (ComplexPoint Y.over) := by
  classical
  let Γ := effectiveNumericalCurveClasses Y.over.hom
  let ω := energyOnEffectiveNumericalClasses Y.over.hom A
  have hω_pos : ∀ d : Γ, d ≠ 0 → (1 : ℝ) ≤ ω d := by
    intro d hd
    have hpos := positiveEnergyOnEffectiveNumericalClasses Y A
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hA d hd
    change 0 < ω d at hpos
    rw [energyOnEffectiveNumericalClasses_apply] at hpos ⊢
    have hlt : (0 : ℤ) < degreeOnNumericalQuotient Y.over.hom A d.1 := by exact_mod_cast hpos
    have hle : (1 : ℤ) ≤ degreeOnNumericalQuotient Y.over.hom A d.1 := by omega
    exact_mod_cast hle
  have hω0 : ω 0 < 1 := by
    change energyOnEffectiveNumericalClasses Y.over.hom A 0 < 1
    rw [map_zero]
    norm_num
  have hω_nonneg : ∀ d : Γ, 0 ≤ ω d := by
    intro d
    by_cases hd : d = 0
    · subst hd; change 0 ≤ energyOnEffectiveNumericalClasses Y.over.hom A 0; rw [map_zero]
    · linarith [hω_pos d hd]
  have hadd : ∀ d₁ d₂ : Γ, d₁ + d₂ = 0 → d₁ = 0 ∧ d₂ = 0 := by
    intro d₁ d₂ hsum
    have h0 : ω d₁ + ω d₂ = 0 := by
      have := congrArg ω hsum
      simpa [ω, map_add, map_zero] using this
    constructor
    · by_contra hne
      linarith [hω_pos d₁ hne, hω_nonneg d₂]
    · by_contra hne
      linarith [hω_pos d₂ hne, hω_nonneg d₁]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, b, deg, bd, corr, a, -, -, -, ha_exp, hbigJ⟩ :=
    (bigJFixed_isEquivariantBigJPoint_iff Y A degx pos fam).mp hJ
  obtain ⟨t, -, -, ht0, hstage⟩ :=
    (bigJFixed_isBigJStageFamily_iff (novikovDegree Y) ω degx pos b deg bd 1 corr a).mp hbigJ
  have heq_coeff : ∀ (k₀ : ℕ) (i : Fin N),
      equivariantBigJStageCoefficient (novikovDegree Y) ω degx pos deg corr 0 0 k₀ i = 0 := by
    intro k₀ i
    rw [bigJFixed_equivariantBigJStageCoefficient_eq]
    have hsum0 :
        (∑ᶠ x ∈ {x : Σ m : ℕ, Γ × (Fin m → ℕ) |
            ¬ (x.1 = 0 ∧ x.2.1 = 0) ∧ ¬ (x.1 = 1 ∧ x.2.1 = 0)},
          (((x.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, x.2.2 j)) •
            Ideal.Quotient.mk (novikovFiltration ω degx pos 0)
              (eulerPolyMonomial Γ degx 0 x.2.1)) *
            eulerStageCorrelator ω degx pos (novikovDegree Y) (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg 0 x.2.1
              (Fin.snoc (α := fun _ => EulerStage ω degx pos 0 ⊗[ℂ] (Fin N →₀ ℂ))
                (fun j => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) 0 (x.2.2 j : ℤ) 0)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) x.2.2 k₀)) = 0 := by
      rw [← finsum_subtype_eq_finsum_cond]
      refine finsum_eq_zero_of_forall_eq_zero fun ⟨x, hx⟩ => ?_
      dsimp only
      by_cases hd : x.2.1 = 0
      · have hm_ne : x.1 ≠ 0 := fun h0 => hx.1 ⟨h0, hd⟩
        let j0 : Fin x.1 := ⟨0, Nat.pos_of_ne_zero hm_ne⟩
        have hcor0 : eulerStageCorrelator ω degx pos (novikovDegree Y)
            (basisCorrelatorExtension corr) Finsupp.basisSingleOne deg 0 x.2.1
            (Fin.snoc (α := fun _ => EulerStage ω degx pos 0 ⊗[ℂ] (Fin N →₀ ℂ))
              (fun j => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) 0 (x.2.2 j : ℤ) 0)
              (1 ⊗ₜ[ℂ] Finsupp.single i 1))
            (Fin.snoc (α := fun _ => ℕ) x.2.2 k₀) = 0 := by
          rw [eulerStageCorrelator_def]
          refine Finset.sum_eq_zero fun idx _ => ?_
          have hprod0 : (List.ofFn fun j : Fin (x.1 + 1) =>
              eulerStageTwist ω degx pos (novikovDegree Y)
                (∑ l : Fin (x.1 + 1), if l < j then (deg (idx l) : ℤ) else 0) 0
                ((Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos 0)).repr
                  (Fin.snoc (α := fun _ => EulerStage ω degx pos 0 ⊗[ℂ] (Fin N →₀ ℂ))
                    (fun j => eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) 0 (x.2.2 j : ℤ) 0)
                    (1 ⊗ₜ[ℂ] Finsupp.single i 1) j) (idx j))).prod = 0 := by
            apply List.prod_eq_zero
            rw [List.mem_ofFn]
            refine ⟨j0.castSucc, ?_⟩
            rw [Fin.snoc_castSucc, LinearMap.map_zero, LinearEquiv.map_zero,
              Finsupp.zero_apply, map_zero]
          rw [hprod0, zero_mul]
        rw [hcor0, mul_zero]
      · have hmem : eulerPolyMonomial Γ degx 0 x.2.1 ∈ novikovFiltration ω degx pos 0 :=
          eulerPolyMonomial_mem_novikovFiltration_of_le ω degx pos 0 (by simpa using hω_pos x.2.1 hd)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, smul_zero, zero_mul]
    rw [hsum0, map_zero]
  have hzero_other : ∀ p : Γ × (J →₀ ℕ), p ≠ (0, 0) →
      eulerStageMonomial ω degx pos 0 p.1 p.2 = 0 := by
    intro p hp
    apply eulerStageMonomial_eq_zero_of_not
    intro h
    have hd : p.1 = 0 := by
      by_contra hne
      have h1 := hω_pos p.1 hne
      have h2 : ω p.1 < 1 := by simpa using h.1
      linarith
    have hm : p.2 = 0 := by
      ext j
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hle : p.2 j ≤ p.2.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have h0 : p.2.degree = 0 := Nat.eq_zero_of_le_zero h.2.1
      omega
    exact hp (Prod.ext hd hm)
  have h00 : eulerStageMonomial ω degx pos 0 (0 : Γ) (0 : J →₀ ℕ) = 1 := by
    rw [eulerStageMonomial_def, eulerPolyMonomial_zero, Finsupp.toMultiset_zero,
      Multiset.sort_zero, List.map_nil, List.prod_nil, mul_one, map_one]
  have hsbc_zero : ∀ h, stageBasisCoordinates ω degx pos b 0 0 h = 0 := by
    intro h
    rw [bigJFixed_stageBasisCoordinates_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zero_mul, TensorProduct.zero_tmul]
  have hsbc_hzero : stageBasisCoordinates ω degx pos b 0 1 0 = 0 := by
    rw [bigJFixed_stageBasisCoordinates_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_zero, Finsupp.zero_apply, map_zero, map_zero, mul_zero, TensorProduct.zero_tmul]
  have ha00 : a 0 0 = fun k : ℤ => if k = 1 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0 := by
    funext k
    have hk := hstage 0 k
    rw [finsum_eq_single _ ((0 : Γ), (0 : J →₀ ℕ)) (fun p hp => by
      rw [hzero_other p hp, hsbc_zero])] at hk
    rw [h00, ht0, map_zero, add_zero] at hk
    have htail : (if k < 0 then ∑ i : Fin N, stageBasisCoordinates ω degx pos b 0
        (equivariantBigJStageCoefficient (novikovDegree Y) ω degx pos deg corr 0 0 (-k - 1).toNat i)
        (bd i) else 0) = 0 := by
      split_ifs
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [heq_coeff, hsbc_zero]
      · rfl
    rw [htail, add_zero] at hk
    have hsbc_eq : stageBasisCoordinates ω degx pos b 0 1 (a 0 0 k) =
        stageBasisCoordinates ω degx pos b 0 1
          (if k = 1 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) := by
      by_cases h1 : k = 1
      · simpa [h1] using hk
      · simpa [h1, hsbc_hzero] using hk
    let evalJ : Fin N → EulerStage ω degx pos 0 ⊗[ℂ] (Fin N →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos 0 :=
      fun j => (TensorProduct.rid ℂ (EulerStage ω degx pos 0)).toLinearMap.comp
        (LinearMap.lTensor (EulerStage ω degx pos 0) (Finsupp.lapply j))
    have hcoord : ∀ (h : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (j : Fin N),
        evalJ j (stageBasisCoordinates ω degx pos b 0 1 h) =
          laurentToEulerStage ω degx pos 0 (Polynomial.toLaurent (b.repr h j)) := by
      intro h j
      rw [bigJFixed_stageBasisCoordinates_eq, map_sum]
      calc (∑ r : Fin N, evalJ j
              ((1 * laurentToEulerStage ω degx pos 0 (Polynomial.toLaurent (b.repr h r))) ⊗ₜ[ℂ]
                Finsupp.single r (1 : ℂ)))
          = ∑ r : Fin N,
              (if r = j then laurentToEulerStage ω degx pos 0 (Polynomial.toLaurent (b.repr h r))
               else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [one_mul]
            change (Finsupp.single r (1 : ℂ) j) •
              laurentToEulerStage ω degx pos 0 (Polynomial.toLaurent (b.repr h r)) = _
            rw [Finsupp.single_apply]
            split_ifs
            · exact one_smul ℂ _
            · exact zero_smul ℂ _
        _ = laurentToEulerStage ω degx pos 0 (Polynomial.toLaurent (b.repr h j)) := by
            simp
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    have hj := congrArg (evalJ j) hsbc_eq
    rw [hcoord, hcoord] at hj
    exact Polynomial.toLaurent_injective
      (bigJFixed_laurentToEulerStage_zero_injective ω degx pos hω0 hadd hj)
  have hexp_one : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ 1
      (fun k : ℤ => if k = 0 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) := by
    refine (borelLoopExpansionAtInfinity_iff (ComplexPoint Y.over) ℂ _ _).mpr ?_
    refine ⟨⟨0, fun i hi => ite_eq_right (ne_of_gt hi)⟩, 1, 1, ?_, ?_, ?_⟩
    · intro c _ hc i
      have h := hc i
      change ((algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) 1).sum _ = 0 at h
      rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)] at h
      simpa using h
    · change (1 : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) =
        (Localization.mk 1 1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] 1
      rw [Localization.mk_one]
      rfl
    · intro i
      change ((algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) 1).sum _ = _
      rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp), one_mul, Nat.cast_zero,
        sub_zero]
      by_cases hi : i = 0
      · subst hi; simp
      · by_cases hnn : 0 ≤ i
        · have hpos : i.toNat ≠ 0 := by omega
          simp [hi, hnn, Polynomial.coeff_one, hpos]
        · simp [hi, hnn]
  have hexp_z : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
      (localizedZ (ComplexPoint Y.over))
      (fun k : ℤ => if k = 1 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) := by
    have hz := borelLoopExpansionAtInfinity_z_mul (ComplexPoint Y.over) ℂ hexp_one
    rw [mul_one, ← localizedZ_def] at hz
    have hfun : (fun k : ℤ => if k - 1 = 0 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) =
        (fun k : ℤ => if k = 1 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) := by
      funext k
      by_cases hk : k = 1
      · subst hk; simp
      · have hne : k - 1 ≠ 0 := sub_ne_zero.mpr hk
        simp [hk, hne]
    rwa [hfun] at hz
  have hfam00 : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ (fam 0 0)
      (fun k : ℤ => if k = 1 then (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) else 0) := by
    simpa [ha00] using ha_exp 0 0
  exact borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint Y.over) ℂ hfam00 hexp_z

end HodgeAtoms
