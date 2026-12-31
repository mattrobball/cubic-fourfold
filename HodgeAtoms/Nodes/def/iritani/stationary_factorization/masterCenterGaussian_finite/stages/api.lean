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

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import Mathlib.RingTheory.LaurentSeries
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.action
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.lambda.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.chern
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.exponent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.operator_inverse
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.weights.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.twist_congr_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_free_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.bundle_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Multiplication
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms
open QRR

section

/-- Lambda exponent of a descendant label. -/
theorem bulkLam_eq {J : Type} [LinearOrder J] (u : J ×ₗ (ℕ ×ₗ ℤ)) :
    bulkLam u = (ofLex (ofLex u).2).2 := by rfl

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

/-- At one fixed curve and square-free monomial the inverse of the two-weight
operator acts by the central normal series on Laurent coefficients. -/
theorem masterCenterGaussian_stages
    (𝒜 : InvertibleSheaf Centre[X,I,r,hr,codimension].over.left)
    (h𝒜 : IsAmple Centre[X,I,r,hr,codimension].over.left 𝒜)
    (ψ : Module.Basis J ℂ (CohomologyRing Centre[X,I,r,hr,codimension]))
    (deg : J → ℕ) (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) :
    let Z := Centre[X,I,r,hr,codimension]
    let V := masterCenterNormalWeightFamily X I r hr codimension g
    let D := effectiveNumericalCurveClasses Z.structureMap
    let ω := energyOnEffectiveNumericalClasses Z.structureMap 𝒜
    let wt := bulkWeightOfFinset deg U
    let pos := bulkPos (U := U)
    let tw := qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt {-1,1} (by decide) V
    let ord := qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt ∅ (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1))
    ∀ (hψ : ∀ i, ψ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i))
      (t t' : (qrrAdmissibleCompletion Z 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs),
      tw.operator (ord.jFunction ψ deg hψ t') = tw.jFunction ψ deg hψ t →
    ∀ (d : D) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)})
      (f : LaurentSeries (LaurentPolynomial (CohomologyRing Z))) (o : ℤ) (c : ℂ),
      (∀ k < o, f.coeff k = 0) →
      (∀ (L : ℕ) (p : ℤ) (b : J), ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly D wt,
        Ideal.Quotient.mk (filtration ω wt pos n) v =
          loopCoord ω wt pos ψ n (p+1) b ((tw.jFunction ψ deg hψ t).1 n) →
        (polyBasis D wt).repr v ((L,d),(a,s)) =
          c * ψ.repr ((f.coeff ((L : ℤ) + o)).coeff p) b) →
      ∀ (L : ℕ) (p : ℤ) (b : J), ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly D wt,
        Ideal.Quotient.mk (filtration ω wt pos n) v =
          loopCoord ω wt pos ψ n (p+1) b ((ord.jFunction ψ deg hψ t').1 n) →
        (polyBasis D wt).repr v ((L,d),(a,s)) =
          c * ψ.repr (((masterCenterQrrNormalSeries X I r hr codimension * f).coeff
            ((L : ℤ) + o)).coeff p) b := by
  intro Z V D ω wt pos tw ord hψ t t' htw d a s f o c hf hrep L p b
  have hW : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ) := by decide
  have hw : ∀ α : ({-1, 1} : Finset ℤ), (α : ℤ) ≠ 0 := fun α hα => hW (hα ▸ α.2)
  have hinv (n : ℕ) :
      (ord.jFunction ψ deg hψ t').1 n =
        qrrStageOperator ω wt pos (CohomologyRing Z)
          (fun α : ({-1, 1} : Finset ℤ) => (α : ℤ))
          (fun α l => -weightChernCharacter Z V α l) hw n
          ((tw.jFunction ψ deg hψ t).1 n) := by
    have hn : (tw.operator (ord.jFunction ψ deg hψ t')).1 n =
        (tw.jFunction ψ deg hψ t).1 n :=
      congrArg (fun x => x.1 n) htw
    rw [qrrNormalizedTwist_operator, qrrOperator_apply_val] at hn
    rw [← hn]
    exact (qrrStageOperator_neg_apply_self ω wt pos (CohomologyRing Z)
      (fun α : ({-1, 1} : Finset ℤ) => (α : ℤ)) (weightChernCharacter Z V) hw n
      ((ord.jFunction ψ deg hψ t').1 n)).symm
  let N := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1
  let H := CohomologyRing Z
  let R : Type := ↥(Subalgebra.center ℂ (LaurentPolynomial H))
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have : IsScalarTower ℚ ℂ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ch : Fin r → R := fun i =>
    ⟨LaurentPolynomial.C (algebraicBundleChernClass Z.over r N ℂ
      (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Z.over r N i⟩
  let u : (LaurentPolynomial H)ˣ := LaurentPolynomial.genericUnit H
  let z : Rˣ :=
    ⟨⟨(u : LaurentPolynomial H), Subalgebra.mem_center_iff.mpr fun x => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 x).eq.symm⟩,
     ⟨(↑u⁻¹ : LaurentPolynomial H), Subalgebra.mem_center_iff.mpr fun x => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) x).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let P : PowerSeries R := qrrNegExpSeries r R ch z
  let iR : R →ₐ[ℂ] LaurentPolynomial H := (Subalgebra.center ℂ (LaurentPolynomial H)).val
  have hiso := masterCenterNormalWeightFamily_iso_normal_and_trivial X I r hr codimension g
  have hchern : ∀ l : ℕ,
      iR (MvPolynomial.aeval ch
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
        LaurentPolynomial.C (weightChernCharacter Z V ⟨-1, by decide⟩ l) := by
    intro l
    rw [weightChernCharacter_def, bundleChernCharacter_of_iso Z hiso.1 l]
    exact bundleChernCharacter_laurent Z r N l
  have hc_one : ∀ l : ℕ,
      weightChernCharacter Z V ⟨1, by decide⟩ l = if l = 0 then 1 else 0 := by
    intro l
    rw [weightChernCharacter_def, bundleChernCharacter_of_iso Z hiso.2 l]
    by_cases hl : l = 0
    · subst hl
      obtain ⟨x⟩ := (inferInstance : Nonempty Z.scheme)
      rw [bundleChernCharacter_zero_eq_rank Z _ x,
        FiniteLocallyFreeSheaf.rank_free_apply PUnit x]
      simp
    · rw [ite_eq_right (fun h => absurd h hl)]
      exact bundleChernCharacter_free_punit_zero Z l hl
  have hz : iR (z : R) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val H
  obtain ⟨hP, hc⟩ := qrrNegExpSeries_coeff_laurent iR z hz r ch (weightChernCharacter Z V)
    hchern hc_one
  have hseries :
      masterCenterQrrNormalSeries X I r hr codimension =
        HahnSeries.ofPowerSeries ℤ (LaurentPolynomial H)
          (PowerSeries.map iR.toRingHom (PowerSeries.subst P (PowerSeries.exp R))) :=
    masterCenterQrrNormalSeries_def X I r hr codimension
  have hω0 : ∀ d₁ : D, 0 ≤ ω d₁ := by
    intro d₁
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      exact le_of_eq (map_zero ω).symm
    · exact le_of_lt (positiveEnergyOnEffectiveNumericalClasses Z 𝒜
        (smoothProjectiveComplexVariety_isGrothendieckProjective Z) h𝒜 d₁ hd₁)
  obtain ⟨Nlam, hNlam⟩ := exists_stageLambda_coordinates wt ω pos
    (fun d₁ d₂ => map_add ω d₁ d₂) hω0 d a s L
  choose Nrep hNrep using hrep
  let Nfin : ℕ :=
    (Finset.range (L + 1)).sup fun k =>
      (Finset.Icc (p - (L : ℤ)) (p + (L : ℤ))).sup fun q =>
        Finset.univ.sup fun idx : J => Nrep k q idx
  refine ⟨max (max L Nlam) Nfin, fun n hn v hv => ?_⟩
  have hLn : L ≤ n := le_trans (le_trans (le_max_left L Nlam) (le_max_left _ Nfin)) hn
  have hNlam_le : Nlam ≤ n := le_trans (le_trans (le_max_right L Nlam) (le_max_left _ Nfin)) hn
  have hNfin_le : Nfin ≤ n := le_trans (le_max_right (max L Nlam) Nfin) hn
  obtain ⟨A, hA_mk, hA_lam⟩ := hNlam n hNlam_le
  have hf_smul : ∀ k < o, (c • f).coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_smul, hf k hk, smul_zero]
  have hy : ∀ k ≤ L, ∀ q : ℤ, p - (L : ℤ) ≤ q → q ≤ p + (L : ℤ) → ∀ idx : J,
      A k (loopCoord ω wt pos ψ n (q + 1) idx ((tw.jFunction ψ deg hψ t).1 n)) =
        ψ.repr (((c • f).coeff ((k : ℤ) + o)).coeff q) idx := by
    intro k hk q hlo hhi idx
    have hNkq : Nrep k q idx ≤ n := by
      refine le_trans ?_ hNfin_le
      refine le_trans ?_ (Finset.le_sup
        (f := fun k => (Finset.Icc (p - (L : ℤ)) (p + (L : ℤ))).sup fun q =>
          Finset.univ.sup fun idx : J => Nrep k q idx)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      refine le_trans ?_ (Finset.le_sup
        (f := fun q => Finset.univ.sup fun idx : J => Nrep k q idx)
        (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
      exact Finset.le_sup (f := fun idx : J => Nrep k q idx) (Finset.mem_univ idx)
    obtain ⟨w, hw_eq⟩ := Ideal.Quotient.mk_surjective
      (loopCoord ω wt pos ψ n (q + 1) idx ((tw.jFunction ψ deg hψ t).1 n))
    rw [← hw_eq, hA_mk k hk w, hNrep k q idx n hNkq w hw_eq]
    rw [HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
  have hact := qrrStageOperator_laurent ω wt pos ψ
    (fun α : ({-1, 1} : Finset ℤ) => (α : ℤ)) (fun α l => -weightChernCharacter Z V α l) hw
    iR P hP hc n L hLn p b A hA_lam ((tw.jFunction ψ deg hψ t).1 n) (c • f) o hf_smul hy
  rw [← hA_mk L le_rfl v, hv, hinv n, hact, hseries, mul_smul_comm,
    HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  rfl

end
end HodgeAtoms
