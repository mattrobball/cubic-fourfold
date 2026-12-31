module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.map_subst
import Mathlib.Algebra.Algebra.Rat

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  {J : Type} [Fintype J] [LinearOrder J]

set_option quotPrecheck false
local notation "Centre[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1
local notation "Primary[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ)
local notation "Regular[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    Polynomial (OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ))

variable (φ : Module.Basis J ℂ
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over)) n))
  (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)
  (j : Fin (r - 1))

/-- Coefficient expansion of the Chern Gaussian on any Laurent input of
inverse order at least o. This uses no cone or correlator equations. -/
theorem masterCenterGaussian_moment
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint Centre[X,I,r,hr,codimension].over) ℂ)))
    (o n : ℤ) (hf : ∀ k < o, f.coeff k = 0) :
    (masterCenterChernGaussian X I r hr codimension j f).coeff (n + o) =
      centerGaussianMoment X I r hr codimension j o n
        (fun l => (masterCenterQrrNormalSeries X I r hr codimension * f).coeff (l + o)) := by
  have hcore :
      ∀ {R A : Type} [CommRing R] [Ring A] [Module R A] [Module Rᵐᵒᵖ A] [IsCentralScalar R A]
        [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R]
        (scalar : R →+* A) (_hsmulR : ∀ (a : R) (x : A), a • x = scalar a * x)
        (csmul : ℂ → A → A)
        (_hcsmul : ∀ (x : ℂ) (a : A), csmul x a = scalar (algebraMap ℂ R x) * a)
        (z : Rˣ) (ch : Fin r → R) (g : LaurentSeries A),
        (∀ k < o, g.coeff k = 0) →
        letI : Algebra ℂ (TrivSqZeroExt R A) :=
          ((TrivSqZeroExt.inlHom R A).comp (algebraMap ℂ R)).toAlgebra
        letI : Algebra ℚ (TrivSqZeroExt R A) :=
          ((algebraMap ℂ (TrivSqZeroExt R A)).comp (algebraMap ℚ ℂ)).toAlgebra
        letI : IsScalarTower ℚ ℂ (TrivSqZeroExt R A) := IsScalarTower.of_algebraMap_eq' rfl
        ((centerGaussianChernEvaluation r hr j
            (Units.map (TrivSqZeroExt.inlHom R A).toMonoidHom z)
            (TrivSqZeroExt.inlHom R A ∘ ch)
            (g.map (TrivSqZeroExt.inrHom R A))).map (TrivSqZeroExt.sndHom R A)).coeff (n + o) =
          if n < 0 then 0 else
            csmul (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-(o + n)))
              (∑ i ∈ Finset.range (2 * n.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
                let b := n.toNat + i - l
                let k := o + (l : ℤ)
                let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) -
                  ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ)
                let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
                  (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
                  (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
                  PowerSeries.coeff (2 * b)
                    (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
                scalar a *
                  (HahnSeries.ofPowerSeries ℤ A
                    (PowerSeries.map scalar
                      (PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R))) * g).coeff
                    ((l : ℤ) + o)) := by
    intro R A _ _ _ _ _ _ _ _ scalar hsmulR csmul hcsmul z ch g hg
    let E := TrivSqZeroExt R A
    let incl : R →+* E := TrivSqZeroExt.inlHom R A
    let : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    let : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    let : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    let zE : Eˣ := Units.map incl.toMonoidHom z
    let chE : Fin r → E := incl ∘ ch
    let gE : LaurentSeries E := g.map (TrivSqZeroExt.inrHom R A)
    let S := MvPolynomial (Fin r) E
    let Sym := MvPolynomial.symmetricSubalgebra (Fin r) E
    let zS : Sˣ := Units.map MvPolynomial.C.toMonoidHom zE
    let gS : LaurentSeries S := gE.map MvPolynomial.C
    let w : Option (Fin r) → ℚˣ := fun i => i.elim 1 (fun _ => -1)
    let roots : Option (Fin r) → S := fun i => i.elim 0 MvPolynomial.X
    let scale : ℂ := (1 - (r : ℂ)) * lambdaPhase r j
    have hw_sum : (∑ i : Option (Fin r), (w i : ℚ)) = 1 - (r : ℚ) := by
      simp [w, Fintype.sum_option, sub_eq_add_neg]
    have hc : (∑ i : Option (Fin r), (w i : ℚ)) ≠ 0 := by
      rw [hw_sum]
      have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
      exact sub_ne_zero.mpr hr1.symm
    have hgS : ∀ k < o, gS.coeff k = 0 := by
      intro k hk
      simp [gS, gE, HahnSeries.map_coeff, hg k hk]
    rw [HahnSeries.map_coeff]
    rw [centerGaussianChernEvaluation_coeff_snd r hr j z ch g (n + o)]
    rw [← esymmEvalAlgHom_def r E chE]
    by_cases hn : n < 0
    · rw [ite_eq_left hn]
      have hcoeff0 :
          (iritaniCenterRamifiedGaussianCoefficient r hr j zS MvPolynomial.X gS).coeff (n + o) = 0 := by
        rw [iritaniCenterRamifiedGaussianCoefficient_coeff,
          iritaniCenterFormalGaussianPrescription_eq r hr zS MvPolynomial.X 1 gS hc, one_mul,
          weightedStationaryGaussianSeries_coeff_eq_zero w roots hc zS gS o hgS (2 * (n + o))
            (by omega),
          mul_zero]
      have hsym0 :
          (⟨(iritaniCenterRamifiedGaussianCoefficient r hr j zS MvPolynomial.X gS).coeff (n + o),
            centerGaussianSymmetricCoefficients r hr j zE gE (n + o)⟩ : Sym) = 0 :=
        Subtype.ext hcoeff0
      rw [hsym0, map_zero, map_zero]
    · rw [ite_eq_right hn]
      let D : ℕ := n.toNat
      have hDn : (D : ℤ) = n := Int.toNat_of_nonneg (by omega)
      let PA : PowerSeries A := PowerSeries.mk fun l => g.coeff (o + l)
      let PE : PowerSeries E := PowerSeries.mk fun l => gE.coeff (o + l)
      let PS : PowerSeries S := PowerSeries.map MvPolynomial.C PE
      let PSym : PowerSeries Sym := PowerSeries.map (algebraMap E Sym) PE
      have hgA : g = HahnSeries.ofPowerSeries ℤ A PA * HahnSeries.single o 1 := by
        refine HahnSeries.ext (funext fun k => ?_)
        rw [HahnSeries.coeff_mul_single, mul_one, PowerSeries.coeff_coe]
        split_ifs with hk
        · exact hg k (by omega)
        · rw [PowerSeries.coeff_mk, show o + ((k - o).natAbs : ℤ) = k by omega]
      have hgS_eq : gS = HahnSeries.single o 1 * HahnSeries.ofPowerSeries ℤ S PS := by
        refine HahnSeries.ext (funext fun k => ?_)
        rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
        split_ifs with hk
        · exact hgS k (by omega)
        · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk,
            show o + ((k - o).natAbs : ℤ) = k by omega]
          rfl
      have hPS_eq : PowerSeries.map Sym.val.toRingHom PSym = PS := by
        refine PowerSeries.ext fun k => ?_
        rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
        rfl
      have hPE_eq : PowerSeries.map (esymmEvalAlgHom r E chE).toRingHom PSym = PE := by
        refine PowerSeries.ext fun k => ?_
        simp only [PSym, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact (esymmEvalAlgHom r E chE).commutes (PowerSeries.coeff k PE)
      have hphase_map :
          ∀ {B₁ B₂ : Type} [CommRing B₁] [Algebra ℚ B₁] [CommRing B₂] [Algebra ℚ B₂]
            (φ : B₁ →+* B₂) (m i : ℕ) (t : B₁),
            φ (PowerSeries.coeff m (stationaryPhase B₁ ^ i * PowerSeries.rescale t (PowerSeries.exp B₁))) =
              PowerSeries.coeff m
                (stationaryPhase B₂ ^ i * PowerSeries.rescale (φ t) (PowerSeries.exp B₂)) := by
        intro B₁ B₂ _ _ _ _ φ m i t
        have hst : PowerSeries.map φ (stationaryPhase B₁) = stationaryPhase B₂ := by
          refine PowerSeries.ext fun k => ?_
          rw [PowerSeries.coeff_map, stationaryPhase_coeff, stationaryPhase_coeff]
          split_ifs
          · exact map_zero φ
          · exact RingHom.map_rat_algebraMap φ _
        rw [← PowerSeries.coeff_map, map_mul, map_pow, hst, ← PowerSeries.rescale_map,
          PowerSeries.map_exp]
      let zSym : Symˣ := Units.map (algebraMap E Sym).toMonoidHom zE
      let ρSym : Sym :=
        ⟨MvPolynomial.esymm (Fin r) E 1, MvPolynomial.esymm_isSymmetric (Fin r) E 1⟩
      have hρSym_val : (Sym.val.toRingHom ρSym : S) = ∑ i : Option (Fin r), roots i := by
        change MvPolynomial.esymm (Fin r) E 1 = ∑ i : Option (Fin r), roots i
        rw [MvPolynomial.esymm_one]
        simp [roots, Fintype.sum_option]
      have hρSym_eval : esymmEvalAlgHom r E chE ρSym = chE ⟨0, by omega⟩ := by
        rw [esymmEvalAlgHom_def]
        change MvPolynomial.aeval chE
          ((MvPolynomial.esymmAlgEquiv (Fin r) E (Fintype.card_fin r)).symm ρSym) = chE ⟨0, by omega⟩
        have h0 : ρSym = ⟨MvPolynomial.esymm (Fin r) E ((⟨0, by omega⟩ : Fin r) + 1),
            MvPolynomial.esymm_isSymmetric (Fin r) E _⟩ := Subtype.ext rfl
        rw [h0, MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]
      have hzSym_val : Sym.val.toRingHom (zSym : Sym) = (zS : S) := rfl
      have hzSymInv_val : Sym.val.toRingHom (↑(zSym⁻¹ : Symˣ) : Sym) = (↑(zS⁻¹ : Sˣ) : S) := rfl
      have hzSym_eval : esymmEvalAlgHom r E chE (zSym : Sym) = (zE : E) := by
        exact (esymmEvalAlgHom r E chE).commutes (zE : E)
      have hzSymInv_eval : esymmEvalAlgHom r E chE (↑(zSym⁻¹ : Symˣ) : Sym) = (↑(zE⁻¹ : Eˣ) : E) := by
        exact (esymmEvalAlgHom r E chE).commutes (↑(zE⁻¹ : Eˣ) : E)
      let rhsSym : Sym :=
        algebraMap E Sym (algebraMap ℂ E (scale ^ (-(o + n)))) *
          ∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
            let b := D + i - l
            let k := o + (l : ℤ)
            let tSym := algebraMap ℚ Sym (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) -
              ρSym * ↑(zSym⁻¹ : Symˣ)
            algebraMap ℚ Sym ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
              (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
              (-(↑(zSym⁻¹ : Symˣ) : Sym)) ^ i * (zSym : Sym) ^ b *
              PowerSeries.coeff (2 * b)
                (stationaryPhase Sym ^ i * PowerSeries.rescale tSym (PowerSeries.exp Sym)) *
              PowerSeries.coeff l (weightedStationaryNormalFactorSym r E zE * PSym)
      have hrhsSym_val :
          (⟨(iritaniCenterRamifiedGaussianCoefficient r hr j zS MvPolynomial.X gS).coeff (n + o),
            centerGaussianSymmetricCoefficients r hr j zE gE (n + o)⟩ : Sym) = rhsSym := by
        apply Subtype.ext
        change (iritaniCenterRamifiedGaussianCoefficient r hr j zS MvPolynomial.X gS).coeff (n + o) =
          Sym.val.toRingHom rhsSym
        rw [iritaniCenterRamifiedGaussianCoefficient_coeff,
          iritaniCenterFormalGaussianPrescription_eq r hr zS MvPolynomial.X 1 gS hc, one_mul,
          show n + o = o + (D : ℤ) by omega,
          weightedStationaryGaussianSeries_coeff w roots hc zS gS o PS hgS_eq D]
        dsimp only [rhsSym]
        rw [map_mul Sym.val.toRingHom]
        congr 1
        · have hno : o + (D : ℤ) = o + n := by omega
          rw [hno]
          rfl
        · rw [map_sum Sym.val.toRingHom]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum Sym.val.toRingHom]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hnf_val :
              PowerSeries.map Sym.val.toRingHom (weightedStationaryNormalFactorSym r E zE) =
                weightedStationaryNormalFactor w roots zS :=
            map_val_weightedStationaryNormalFactorSym r E zE
          rw [map_mul Sym.val.toRingHom, map_mul Sym.val.toRingHom, map_mul Sym.val.toRingHom,
            map_mul Sym.val.toRingHom, map_pow Sym.val.toRingHom, map_pow Sym.val.toRingHom,
            map_neg Sym.val.toRingHom, RingHom.map_rat_algebraMap Sym.val.toRingHom, hw_sum,
            hphase_map (B₁ := Sym) (B₂ := S) Sym.val.toRingHom, map_sub Sym.val.toRingHom,
            map_mul Sym.val.toRingHom, RingHom.map_rat_algebraMap Sym.val.toRingHom, hρSym_val,
            hzSym_val, hzSymInv_val, Fintype.card_option, Fintype.card_fin,
            ← PowerSeries.coeff_map, map_mul (PowerSeries.map Sym.val.toRingHom), hnf_val, hPS_eq]
      rw [hrhsSym_val]
      have hqrr_incl :
          PowerSeries.map incl (qrrNegExpSeries r R ch z) = qrrNegExpSeries r E chE zE := by
        refine PowerSeries.ext fun k => ?_
        rw [PowerSeries.coeff_map, qrrNegExpSeries_def, qrrNegExpSeries_def, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]
        split_ifs
        · exact map_zero incl
        · simp only [map_neg, map_sum, map_mul, RingHom.map_rat_algebraMap]
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lm _ => ?_
          congr 1
          · congr 1
            cases α with
            | none =>
              simp only [Option.elim_none]
              split_ifs <;> simp
            | some u =>
              simp only [Option.elim_some]
              rw [MvPolynomial.map_aeval_eq_aeval_map (φ := incl) (ψ := incl)]
              · congr 1
                rw [MvPolynomial.map_map]
                congr 2
                exact RingHom.ext fun q => RingHom.map_rat_algebraMap incl q
              · exact RingHom.ext fun _ => rfl
          · exact map_units_coe_zpow incl z zE rfl ((lm.2 : ℤ) - 1)
      have hnf_incl :
          PowerSeries.subst (qrrNegExpSeries r E chE zE) (PowerSeries.exp E) =
            PowerSeries.map incl (PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R)) := by
        have hq0 : PowerSeries.constantCoeff (qrrNegExpSeries r R ch z) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qrrNegExpSeries_def,
            PowerSeries.coeff_mk]
          simp
        rw [powerSeries_map_subst_gen
          (A := R) (B := E) (A' := R) (B' := E)
          (Φ := incl) (ψ := incl) (hcomm := fun _ => rfl)
          (a := qrrNegExpSeries r R ch z) (ha := hq0) (f := PowerSeries.exp R),
          hqrr_incl, PowerSeries.map_exp]
      let nf := PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R)
      have hprod_coeff : ∀ l : ℕ,
          PowerSeries.coeff l (PowerSeries.map incl nf * PE) =
            TrivSqZeroExt.inr
              ((HahnSeries.ofPowerSeries ℤ A (PowerSeries.map scalar nf) * g).coeff ((l : ℤ) + o)) := by
        intro l
        have h1 :
            (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map scalar nf) * g).coeff ((l : ℤ) + o) =
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l,
                scalar (PowerSeries.coeff p.1 nf) * g.coeff (o + (p.2 : ℤ)) := by
          conv_lhs => rw [hgA]
          rw [← mul_assoc, ← map_mul (HahnSeries.ofPowerSeries ℤ A),
            HahnSeries.coeff_mul_single_add, mul_one, HahnSeries.ofPowerSeries_apply_coeff,
            PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        rw [h1, PowerSeries.coeff_mul]
        change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, _ =
          TrivSqZeroExt.inrHom R A
            (∑ p ∈ Finset.HasAntidiagonal.antidiagonal l,
              scalar (PowerSeries.coeff p.1 nf) * g.coeff (o + (p.2 : ℤ)))
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        change TrivSqZeroExt.inl (PowerSeries.coeff p.1 nf) *
          TrivSqZeroExt.inr (g.coeff (o + (p.2 : ℤ))) = _
        rw [TrivSqZeroExt.inl_mul_inr, hsmulR]
        rfl
      have heval_rhs :
          esymmEvalAlgHom r E chE rhsSym =
            TrivSqZeroExt.inr (csmul (scale ^ (-(o + n)))
              (∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
                let b := D + i - l
                let k := o + (l : ℤ)
                let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) -
                  ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ)
                let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
                  (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
                  (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
                  PowerSeries.coeff (2 * b)
                    (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
                scalar a * (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map scalar nf) * g).coeff
                  ((l : ℤ) + o))) := by
        let evalHom : Sym →+* E := (esymmEvalAlgHom r E chE).toRingHom
        have hrat_eval : ∀ q : ℚ,
            evalHom (algebraMap ℚ Sym q) = incl (algebraMap ℚ R q) := by
          intro q
          rw [RingHom.map_rat_algebraMap evalHom q, ← RingHom.map_rat_algebraMap incl q]
        have hnf_eval :
            PowerSeries.map evalHom (weightedStationaryNormalFactorSym r E zE) =
              PowerSeries.subst (qrrNegExpSeries r E chE zE) (PowerSeries.exp E) :=
          map_esymmEvalAlgHom_weightedStationaryNormalFactorSym r E chE zE
        change evalHom rhsSym = _
        dsimp only [rhsSym]
        rw [map_mul evalHom]
        have hcomm_scale :
            evalHom (algebraMap E Sym (algebraMap ℂ E (scale ^ (-(o + n))))) =
              algebraMap ℂ E (scale ^ (-(o + n))) :=
          (esymmEvalAlgHom r E chE).commutes _
        rw [hcomm_scale]
        have hsum_eq :
            evalHom
              (∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
                let b := D + i - l
                let k := o + (l : ℤ)
                let tSym := algebraMap ℚ Sym (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) -
                  ρSym * ↑(zSym⁻¹ : Symˣ)
                algebraMap ℚ Sym ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
                  (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
                  (-(↑(zSym⁻¹ : Symˣ) : Sym)) ^ i * (zSym : Sym) ^ b *
                  PowerSeries.coeff (2 * b)
                    (stationaryPhase Sym ^ i * PowerSeries.rescale tSym (PowerSeries.exp Sym)) *
                  PowerSeries.coeff l (weightedStationaryNormalFactorSym r E zE * PSym)) =
            TrivSqZeroExt.inr
              (∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
                let b := D + i - l
                let k := o + (l : ℤ)
                let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) -
                  ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ)
                let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
                  (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
                  (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
                  PowerSeries.coeff (2 * b)
                    (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
                scalar a * (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map scalar nf) * g).coeff
                  ((l : ℤ) + o)) := by
          change evalHom _ = TrivSqZeroExt.inrHom R A _
          rw [map_sum evalHom, map_sum (TrivSqZeroExt.inrHom R A)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum evalHom, map_sum (TrivSqZeroExt.inrHom R A)]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only
          rw [map_mul evalHom, map_mul evalHom, map_mul evalHom, map_mul evalHom,
            map_pow evalHom, map_pow evalHom, map_neg evalHom]
          have hzE_eq : evalHom (zSym : Sym) = (zE : E) := hzSym_eval
          have hzEInv_eq : evalHom (↑(zSym⁻¹ : Symˣ) : Sym) = (↑(zE⁻¹ : Eˣ) : E) := hzSymInv_eval
          have hρE_eq : evalHom ρSym = chE ⟨0, by omega⟩ := hρSym_eval
          rw [hrat_eval, hzE_eq, hzEInv_eq]
          have hphase_eq :
              evalHom
                (PowerSeries.coeff (2 * (D + i - l))
                  (stationaryPhase Sym ^ i * PowerSeries.rescale
                    (algebraMap ℚ Sym (1 - ((r + 1 : ℕ) : ℚ) / 2 - ((o + (l : ℤ) : ℤ) : ℚ)) -
                      ρSym * ↑(zSym⁻¹ : Symˣ))
                    (PowerSeries.exp Sym))) =
              incl (PowerSeries.coeff (2 * (D + i - l))
                (stationaryPhase R ^ i * PowerSeries.rescale
                  (algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - ((o + (l : ℤ) : ℤ) : ℚ)) -
                    ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ))
                  (PowerSeries.exp R))) := by
            rw [hphase_map (B₁ := Sym) (B₂ := E) evalHom, hphase_map (B₁ := R) (B₂ := E) incl]
            rw [map_sub evalHom, map_mul evalHom, hrat_eval, hρE_eq, hzEInv_eq,
              map_sub incl, map_mul incl]
            rfl
          have hnormal_eq :
              evalHom (PowerSeries.coeff l (weightedStationaryNormalFactorSym r E zE * PSym)) =
                PowerSeries.coeff l (PowerSeries.map incl nf * PE) := by
            rw [← PowerSeries.coeff_map, map_mul (PowerSeries.map evalHom), hnf_eval, hPE_eq,
              hnf_incl]
          rw [hphase_eq, hnormal_eq, hprod_coeff l]
          have hcoef_eq :
              incl (algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ (o + (l : ℤ)) *
                  (Nat.doubleFactorial (2 * (D + i - l) - 1) : ℚ))) *
                (-(↑(zE⁻¹ : Eˣ) : E)) ^ i * (zE : E) ^ (D + i - l) *
                incl (PowerSeries.coeff (2 * (D + i - l))
                  (stationaryPhase R ^ i * PowerSeries.rescale
                    (algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - ((o + (l : ℤ) : ℤ) : ℚ)) -
                      ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ))
                    (PowerSeries.exp R))) =
              TrivSqZeroExt.inl
                (algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ (o + (l : ℤ)) *
                  (Nat.doubleFactorial (2 * (D + i - l) - 1) : ℚ)) *
                  (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ (D + i - l) *
                  PowerSeries.coeff (2 * (D + i - l))
                    (stationaryPhase R ^ i * PowerSeries.rescale
                      (algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - ((o + (l : ℤ) : ℤ) : ℚ)) -
                        ch ⟨0, by omega⟩ * ↑(z⁻¹ : Rˣ))
                      (PowerSeries.exp R))) := by
            change incl _ * (-incl (↑(z⁻¹ : Rˣ) : R)) ^ i * (incl (z : R)) ^ (D + i - l) * incl _ =
              incl _
            rw [← map_neg incl, ← map_pow incl, ← map_pow incl, ← map_mul incl, ← map_mul incl,
              ← map_mul incl]
          rw [hcoef_eq, TrivSqZeroExt.inl_mul_inr, hsmulR]
          rfl
        rw [hsum_eq]
        change TrivSqZeroExt.inl (algebraMap ℂ R (scale ^ (-(o + n)))) * TrivSqZeroExt.inr _ = _
        rw [TrivSqZeroExt.inl_mul_inr, hsmulR]
        congr 1
        rw [← hcsmul]
      rw [heval_rhs]
      exact TrivSqZeroExt.snd_inr R _
  have hcenter :
      ∀ {A : Type} [Ring A] [Algebra ℂ A]
        (z : (↥(Subalgebra.center ℂ A))ˣ)
        (ch : Fin r → Subalgebra.center ℂ A)
        (g : LaurentSeries A),
        (∀ k < o, g.coeff k = 0) →
        let R : Type := ↥(Subalgebra.center ℂ A)
        let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
        letI left : Module R A := Module.compHom A scalar
        letI right : Module Rᵐᵒᵖ A :=
          Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
        letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
        let E := TrivSqZeroExt R A
        letI commRingE : CommRing E := @TrivSqZeroExt.commRing R A _ _ left right symmetric
        let incl : R →+* E := @TrivSqZeroExt.inlHom R A _ _ left right
        letI algR : Algebra ℂ R := @Subalgebra.algebra ℂ A _ _ _ (Subalgebra.center ℂ A)
        letI algC : @Algebra ℂ E _ commRingE.toSemiring :=
          @RingHom.toAlgebra ℂ E _ commRingE.toCommSemiring
            (@RingHom.comp ℂ R E _ _ commRingE.toNonAssocSemiring incl
              (@algebraMap ℂ R _ _ algR))
        letI algQ : @Algebra ℚ E _ commRingE.toSemiring :=
          @RingHom.toAlgebra ℚ E _ commRingE.toCommSemiring
            (@RingHom.comp ℚ ℂ E _ _ commRingE.toNonAssocSemiring
              (@algebraMap ℂ E _ commRingE.toSemiring algC) (@algebraMap ℚ ℂ _ _ _))
        letI tower : @IsScalarTower ℚ ℂ E _
            (@Algebra.toSMul ℂ E _ commRingE.toSemiring algC)
            (@Algebra.toSMul ℚ E _ commRingE.toSemiring algQ) :=
          @IsScalarTower.of_algebraMap_eq' ℚ ℂ E _ _ commRingE.toSemiring _ algC algQ rfl
        letI moduleRE : @Module R E _ commRingE.toAddCommMonoid :=
          @TrivSqZeroExt.module R R A _ _ _ _ left
        let inrTerm := @TrivSqZeroExt.inrHom R A _ _ left
        let funLikeInr := @LinearMap.instFunLike R R A E _ _ _ commRingE.toAddCommMonoid
          left moduleRE (@RingHom.id R _)
        let zeroHomInr : @ZeroHomClass _ A E _ commRingE.toZero funLikeInr :=
          @ZeroHomClass.mk _ A E _ commRingE.toZero funLikeInr (fun h => h.map_zero)
        let sndTerm := @TrivSqZeroExt.sndHom R A _ _ left
        let funLikeSnd := @LinearMap.instFunLike R R E A _ _ commRingE.toAddCommMonoid _
          moduleRE left (@RingHom.id R _)
        let zeroHomSnd : @ZeroHomClass _ E A commRingE.toZero _ funLikeSnd :=
          @ZeroHomClass.mk _ E A commRingE.toZero _ funLikeSnd (fun h => h.map_zero)
        let gauss := @centerGaussianChernEvaluation E commRingE algC algQ tower r hr j
          (@Units.map R E _ commRingE.toMonoid
            (@RingHom.toMonoidHom R E _ commRingE.toNonAssocSemiring incl) z) (incl ∘ ch)
          (@HahnSeries.map ℤ A E _ _ commRingE.toZero g
            _ funLikeInr zeroHomInr inrTerm)
        letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
        let nf := PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R)
        let ρ := ch ⟨0, by omega⟩
        let scale := (1 - (r : ℂ)) * lambdaPhase r j
        (@HahnSeries.map ℤ E A _ commRingE.toZero _ gauss
          _ funLikeSnd zeroHomSnd sndTerm).coeff (n + o) =
          if n < 0 then 0 else
            scale ^ (-(o + n)) •
              ∑ i ∈ Finset.range (2 * n.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
                let b := n.toNat + i - l
                let k := o + (l : ℤ)
                let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
                let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
                  (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
                  (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
                  PowerSeries.coeff (R := R) (2 * b)
                    (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
                (a : A) *
                  (HahnSeries.ofPowerSeries ℤ A
                    (PowerSeries.map (Subalgebra.center ℂ A).val.toRingHom nf) * g).coeff
                    ((l : ℤ) + o) := by
    intro A _ _ z ch g hg
    let R : Type := ↥(Subalgebra.center ℂ A)
    let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
    let left : Module R A := Module.compHom A scalar
    let right : Module Rᵐᵒᵖ A :=
      Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
    let symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
    let algQ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
    let tower : IsScalarTower ℚ ℂ R := IsScalarTower.of_algebraMap_eq' rfl
    exact @hcore R A _ _ left right symmetric _ algQ tower scalar (fun _ _ => rfl) (· • ·)
      (fun x a => by
        rw [Algebra.smul_def]
        exact congrArg (· * a) ((Subalgebra.center ℂ A).val.commutes x).symm) z ch g hg
  rw [masterCenterChernGaussian_def, cohomologicalCenterChernGaussian_def,
    masterCenterQrrNormalSeries_def, centerGaussianMoment_def]
  let data := masterCenterNormalData X I r hr codimension
  let Y := data.1.over
  let N := data.2.2.2.2.2.2.1
  let F := ComplexPoint Y
  let c := algebraicBundleChernClass Y r N ℂ
  let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Y r N i⟩
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let u : Aˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  exact @hcenter A _ _ z ch f hf

end

end HodgeAtoms
