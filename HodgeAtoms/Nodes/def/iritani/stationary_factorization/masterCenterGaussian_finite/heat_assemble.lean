module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_glue
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_moment_eq
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_constants.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- Finite heat evolution of a normalized ordinary solution at the master center, stated without
outer `let` chains so `masterCenterGaussian_heat` delegates directly to it. -/
theorem heat_center_solution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [LinearOrder J]
    (degree : J → ℕ) (j : Fin (r - 1))
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))
    (y : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap →
      (↥U →₀ ℕ) → ℤ →
      LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (t₀ : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap × ℤ →
      (↥U →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
    (v₀ : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap × ℤ →
      (↥U →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (ht₀0 : t₀ 0 0 = 0)
    (hv₀0 : v₀ 0 0 = Polynomial.C (1 : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hsupp₀ : ∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
      t₀ x m = 0 ∧ v₀ x m = 0)
    (hP₀ : ∀ x m,
      (∀ a : ℕ, (a : ℤ) + (letI := smoothOfRelativeDimension_dim (masterCenterNormalData X I r hr codimension).1
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          (masterCenterNormalData X I r hr codimension).1.over
          (TopologicalSpace.dim (masterCenterNormalData X I r hr codimension).1.over.left) x.1 - 2 * x.2 +
          (m.embDomain (Function.Embedding.subtype _)).sum
            (fun b count => (count : ℤ) * (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))) ≠ 2 →
        t₀ x m a = 0) ∧
      (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + (letI := smoothOfRelativeDimension_dim (masterCenterNormalData X I r hr codimension).1
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          (masterCenterNormalData X I r hr codimension).1.over
          (TopologicalSpace.dim (masterCenterNormalData X I r hr codimension).1.over.left) x.1 - 2 * x.2 +
          (m.embDomain (Function.Embedding.subtype _)).sum
            (fun b count => (count : ℤ) * (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))) ≠ 0 →
        ((v₀ x m).coeff n) a = 0))
    (hord₀ : OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1
      (fun b : ↥U => (degree (ofLex b.1).1 : ℤ)) (fun d => (d, 0)) (fun _ => 1) t₀ v₀
      (fun x m p => ((-1 : ℂ) ^ (((masterFourierNovikovExponents X I r hr codimension g).2.2 x.1).2)) •
        (y x.1 m x.2).coeff p)) :
    ∃ (t : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap × ℤ →
        (↥U →₀ ℕ) →
        OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
      (v : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap × ℤ →
        (↥U →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)),
      t 0 0 = 0 ∧
      v 0 0 = Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
        (1 : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) ∧
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
        t x m = 0 ∧ v x m = 0) ∧
      (∀ x m,
        (∀ a : ℕ, (a : ℤ) + (letI := smoothOfRelativeDimension_dim (masterCenterNormalData X I r hr codimension).1
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            (masterCenterNormalData X I r hr codimension).1.over
            (TopologicalSpace.dim (masterCenterNormalData X I r hr codimension).1.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum
              (fun b count => (count : ℤ) * (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))) ≠ 2 →
          t x m a = 0) ∧
        (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + (letI := smoothOfRelativeDimension_dim (masterCenterNormalData X I r hr codimension).1
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            (masterCenterNormalData X I r hr codimension).1.over
            (TopologicalSpace.dim (masterCenterNormalData X I r hr codimension).1.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum
              (fun b count => (count : ℤ) * (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))) ≠ 0 →
          ((v x m).coeff n) a = 0)) ∧
      OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1
        (fun b : ↥U => (degree (ofLex b.1).1 : ℤ)) (fun d => (d, 0))
        (fun d => Complex.exp (hScalar r j.val * ((((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℤ) : ℂ)))
        t v
        (fun x m p => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
          centerGaussianMoment X I r hr codimension j
            (((masterFourierNovikovExponents X I r hr codimension g).2.2 x.1).2 -
              (m.embDomain (Function.Embedding.subtype _)).sum
                (fun b count => (count : ℤ) * (ofLex (ofLex b).2).2))
            x.2 (y x.1 m)).coeff p) := by
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let B := J ×ₗ (ℕ ×ₗ ℤ)
  let scalarJ : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
  let ρd (d : D) : ℤ := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
  let θ (b : B) : ℤ := degree (ofLex b).1
  let lambdaPower (b : B) : ℤ := (ofLex (ofLex b).2).2
  let weight (b : B) : ℤ := 2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
  let χ : D → ℂ := fun d => Complex.exp (hScalar r j.val * (ρd d : ℂ))
  let N := data.2.2.2.2.2.2.1
  let detN : InvertibleSheaf Z.scheme := (FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N
  let ρHom : glueCurveGroup Z →+ ℤ := degreeOnNumericalQuotient Z.over.hom detN
  have hρd : ∀ d : D, ρd d = ρHom d.val :=
    masterFourierNovikovExponents_center_snd X I r hr codimension g
  let ρ_C : H := algebraicBundleChernClass Z.over r N ℂ
    ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  have hρ_comm : ∀ x : H, Commute x ρ_C := by
    intro x
    have h1 := masterCenterNormalData_rho_eq X I r hr codimension
    dsimp only at h1
    change Commute x (algebraicBundleChernClass data.1.over r data.2.2.2.2.2.2.1 ℂ _)
    rw [h1]
    exact ordinaryCohomologyRing_commute_of_even (ComplexPoint data.1.over) even_two _ x
  have hθ_odd : ∀ b : B, Odd (θ b) ↔ Odd (weight b) := fun b => by
    dsimp only [θ, weight]
    rw [Int.odd_iff, Int.odd_iff]
    omega
  have hχ0 : χ 0 = 1 := by
    dsimp only [χ]
    rw [hρd 0]
    change Complex.exp (hScalar r j.val * ((ρHom 0 : ℤ) : ℂ)) = 1
    rw [map_zero, Int.cast_zero, mul_zero, Complex.exp_zero]
  have hχAdd : ∀ d d' : D, χ (d + d') = χ d * χ d' := fun d d' => by
    dsimp only [χ]
    rw [hρd (d + d'), hρd d, hρd d']
    change Complex.exp (hScalar r j.val * ((ρHom (d.val + d'.val) : ℤ) : ℂ)) = _
    rw [map_add, Int.cast_add, mul_add, Complex.exp_add]
  let ω : ℂ := lambdaPhase r j.val
  have hω : ω ≠ 0 := by
    intro h0
    have h1 := lambdaPhase_hScalar_zpow r j.val hr 1
    change (-ω) ^ (-1 : ℤ) = Complex.exp (hScalar r j.val * ((1 : ℤ) : ℂ)) at h1
    rw [h0, neg_zero, zero_zpow (-1 : ℤ) (by decide)] at h1
    exact Complex.exp_ne_zero _ h1.symm
  have hχ_eq : ∀ d : D, (-ω) ^ (-ρHom d.val) = χ d := fun d => by
    dsimp only [ω, χ]
    rw [← hρd d]
    exact lambdaPhase_hScalar_zpow r j.val hr (ρd d)
  have hweight_sum : ∀ (m : ↥U →₀ ℕ),
      (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) * weight b) =
        m.sum (fun u count => (count : ℤ) * weight u.1) := fun m => by
    rw [Finsupp.embDomain_eq_mapDomain,
      Finsupp.sum_mapDomain_index_inj (Function.Embedding.subtype _).injective]
    rfl
  have hlam_sum : ∀ (m : ↥U →₀ ℕ),
      (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) * lambdaPower b) =
        m.sum (fun u count => (count : ℤ) * lambdaPower u.1) := fun m => by
    rw [Finsupp.embDomain_eq_mapDomain,
      Finsupp.sum_mapDomain_index_inj (Function.Embedding.subtype _).injective]
    rfl
  have hP₀' : ∀ x m,
      (∀ a : ℕ, (a : ℤ) + (letI := smoothOfRelativeDimension_dim Z
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 2 → t₀ x m a = 0) ∧
      (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + (letI := smoothOfRelativeDimension_dim Z
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 0 → ((v₀ x m).coeff n) a = 0) := by
    intro x m
    refine ⟨fun a ha => (hP₀ x m).1 a ?_, fun n a ha => (hP₀ x m).2 n a ?_⟩
    · rw [hweight_sum m]; exact ha
    · rw [hweight_sum m]; exact ha
  have hord₀' : OrdinaryFourierSolutionValue Z (fun u : ↥U => θ u.1) (fun d => (d, 0)) (fun _ => 1)
      t₀ v₀ (fun x m p => ((-1 : ℂ) ^ (ρHom x.1.val)) • (y x.1 m x.2).coeff p) := by
    have hfun0 : (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        ((-1 : ℂ) ^ (ρd x.1)) • (y x.1 m x.2).coeff p) =
      (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        ((-1 : ℂ) ^ (ρHom x.1.val)) • (y x.1 m x.2).coeff p) := by
      funext x m p
      rw [hρd x.1]
    rwa [hfun0] at hord₀
  refine Exists.elim (exists_center_divisor_basis X I r hr codimension g) fun N_b h1 =>
    Exists.elim h1 fun b h2 =>
    Exists.elim h2 fun deg h3 =>
    Exists.elim h3 fun B_pair h4 =>
    Exists.elim h4 fun cor h5 =>
    Exists.elim h5 fun u₀ h6 =>
    Exists.elim h6 fun r₀ h7 =>
    Exists.elim h7 fun δ h8 =>
    Exists.elim h8 fun N_op h9 =>
    Exists.elim h9 fun ηr_coeff hbasis => ?_
  have hglue := heat_glue_solution Z θ weight lambdaPower hθ_odd
    ρHom ρ_C hρ_comm r hr ω hω χ hχ0 hχAdd hχ_eq b deg B_pair cor u₀ r₀ δ N_op ηr_coeff
    hbasis.1 hbasis.2.1 hbasis.2.2.1 hbasis.2.2.2.1 hbasis.2.2.2.2.1
    hbasis.2.2.2.2.2.1 hbasis.2.2.2.2.2.2.1 hbasis.2.2.2.2.2.2.2.1
    (fun d => by rw [← hρd d]; exact hbasis.2.2.2.2.2.2.2.2.1 d)
    hbasis.2.2.2.2.2.2.2.2.2
    U y t₀ v₀ ht₀0 hv₀0 hsupp₀ hP₀' hord₀'
  refine Exists.elim hglue fun t hgt => Exists.elim hgt fun v hres => ?_
  have hord_cm : OrdinaryFourierSolutionValue Z (fun u : ↥U => θ u.1) (fun d => (d, 0)) χ t v
      (fun x m p => (centerGaussianMoment X I r hr codimension j
        (ρd x.1 - (m.embDomain (Function.Embedding.subtype _)).sum
          (fun b count => (count : ℤ) * lambdaPower b)) x.2 (y x.1 m)).coeff p) := by
    have hfun : (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        (abstractGaussianMoment ρ_C hρ_comm r ω
          (ρHom x.1.val - m.sum (fun u count => (count : ℤ) * lambdaPower u.1))
          x.2 (y x.1 m)).coeff p) =
      (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        (centerGaussianMoment X I r hr codimension j
          (ρd x.1 - (m.embDomain (Function.Embedding.subtype _)).sum
            (fun b count => (count : ℤ) * lambdaPower b)) x.2 (y x.1 m)).coeff p) := by
      funext x m p
      rw [hρd x.1, hlam_sum m,
        abstractGaussianMoment_eq_centerGaussianMoment X I r hr codimension j hρ_comm]
    have hord := hres.2.2.2.2
    rwa [hfun] at hord
  refine ⟨t, fun x m => scalarJ • v x m, hres.1, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hres.2.1, Polynomial.smul_C]
  · intro x m hcond
    exact ⟨(hres.2.2.1 x m hcond).1, by dsimp only; rw [(hres.2.2.1 x m hcond).2, smul_zero]⟩
  · intro x m
    refine ⟨fun a ha => (hres.2.2.2.1 x m).1 a (by rw [← hweight_sum m]; exact ha),
      fun k a ha => ?_⟩
    dsimp only
    rw [AddMonoidAlgebra.coeff_smul_apply scalarJ (v x m) k, DirectSum.smul_apply,
      (hres.2.2.2.1 x m).2 k a (by rw [← hweight_sum m]; exact ha), smul_zero]
  · have hs := ordinaryFourierSolutionValue_smul Z (fun u : ↥U => θ u.1) (fun d => (d, 0)) χ t scalarJ hord_cm
    have hv : (scalarJ • v) = (fun x m => scalarJ • v x m) := by
      funext x m
      rw [Pi.smul_apply, Pi.smul_apply]
    have ho : (scalarJ • fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        (centerGaussianMoment X I r hr codimension j
          (ρd x.1 - (m.embDomain (Function.Embedding.subtype _)).sum
            (fun b count => (count : ℤ) * lambdaPower b)) x.2 (y x.1 m)).coeff p) =
      (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        (scalarJ • centerGaussianMoment X I r hr codimension j
          (ρd x.1 - (m.embDomain (Function.Embedding.subtype _)).sum
            (fun b count => (count : ℤ) * lambdaPower b)) x.2 (y x.1 m)).coeff p) := by
      funext x m p
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply]
    rw [hv, ho] at hs
    exact hs

end HodgeAtoms
