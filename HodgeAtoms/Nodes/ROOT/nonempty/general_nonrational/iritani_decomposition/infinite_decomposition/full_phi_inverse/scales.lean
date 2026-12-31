module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.laurent_plus
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
public import TauCeti.LinearAlgebra.Graded.LinearMap

public section

open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The scalar phase `a_l` attached to the `l`-th center branch. -/
noncomputable abbrev iritaniSourceCoefficient (r : ℕ) (l : Fin (r - 1)) : ℂ :=
  (-1) ^ l.val *
    Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1))

/-- The nonzero scalar amplitude-phase factor attached to a center branch. -/
noncomputable abbrev iritaniTargetCoefficient (r : ℕ) (j : ℕ) : ℂ :=
  (qAmplitude r : ℂ) * qPhase r j

/-- The source branch coefficient is nonzero. -/
theorem iritaniSourceCoefficient_ne_zero (r : ℕ) (l : Fin (r - 1)) :
    iritaniSourceCoefficient r l ≠ 0 := by
  unfold iritaniSourceCoefficient
  have h1 : (-1 : ℂ) ^ l.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1)) ≠ 0 :=
    Complex.exp_ne_zero _
  exact mul_ne_zero h1 h2

/-- The target branch coefficient is nonzero for `r ≥ 2`. -/
theorem iritaniTargetCoefficient_ne_zero {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    iritaniTargetCoefficient r j ≠ 0 := by
  unfold iritaniTargetCoefficient
  have hpos : 0 < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hsqrt : Real.sqrt ((r : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hq : qAmplitude r ≠ 0 := by
    rw [qAmplitude_def]
    exact inv_ne_zero hsqrt
  have hqC : (qAmplitude r : ℂ) ≠ 0 := by exact_mod_cast hq
  have hp : qPhase r j ≠ 0 := by
    rw [qPhase_def]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero hqC hp

/-- The scalar monomial `v a^k` is a unit when `v ≠ 0`. -/
theorem blowupMonomial_isUnit_of_ne_zero (r : ℤ) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    IsUnit (blowupMonomial r v k) := by
  refine ⟨⟨blowupMonomial r v k, blowupMonomial r v⁻¹ (-k), ?_, ?_⟩, rfl⟩
  · rw [blowupMonomial_mul, mul_inv_cancel₀ hv]
    have hk : k + -k = 0 := by omega
    rw [hk]
    unfold blowupMonomial
    simp
  · rw [blowupMonomial_mul, inv_mul_cancel₀ hv]
    have hk : -k + k = 0 := by omega
    rw [hk]
    unfold blowupMonomial
    simp

/-- If `x y = 1` and `y x = 1` in a monoid with zero, then `Ring.inverse x = y`. -/
theorem ring_inverse_eq_of_mul_eq_one {R : Type*} [MonoidWithZero R] {x y : R}
    (hxy : x * y = 1) (hyx : y * x = 1) : Ring.inverse x = y := by
  have hx : IsUnit x := ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  calc
    Ring.inverse x = Ring.inverse x * 1 := (mul_one _).symm
    _ = Ring.inverse x * (x * y) := by rw [hxy]
    _ = (Ring.inverse x * x) * y := by rw [mul_assoc]
    _ = 1 * y := by rw [Ring.inverse_mul_cancel x hx]
    _ = y := one_mul y

/-- The inverse of a nonzero scalar monomial. -/
theorem ring_inverse_blowupMonomial (r : ℤ) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    Ring.inverse (blowupMonomial r v k) = blowupMonomial r v⁻¹ (-k) := by
  apply ring_inverse_eq_of_mul_eq_one
  · rw [blowupMonomial_mul, mul_inv_cancel₀ hv]
    have hk : k + -k = 0 := by omega
    rw [hk]
    unfold blowupMonomial
    simp
  · rw [blowupMonomial_mul, inv_mul_cancel₀ hv]
    have hk : -k + k = 0 := by omega
    rw [hk]
    unfold blowupMonomial
    simp

/-- Every scalar monomial is homogeneous of degree `k` times the degree of `a`. -/
theorem blowupMonomial_mem_grading (r : ℤ) (v : ℂ) (k : ℤ) :
    blowupMonomial r v k ∈ (blowupLaurent ℂ r).grading
      (k * (if Even r then (-2 : ℤ) else -1)) := by
  let laur := blowupLaurent ℂ r
  let p := laur.presentation
  apply laurent_mem_grading_of_coefficient p
  intro j l hne
  rw [blowupCoefficient_monomial] at hne
  by_cases h : j = 0 ∧ l = k
  · rcases h with ⟨rfl, rfl⟩
    simp only [ite_true, ne_eq, not_false_eq_true] at hne
    norm_num
  · simp [h] at hne

/-- Recovering the degree of a homogeneous element of the Laurent grading from a nonzero
coefficient. -/
theorem laurentGrading_degree_of_coefficient (r : ℤ) (d : ℤ) (j : ℕ) (k : ℤ)
    {x : (blowupLaurent ℂ r).carrier}
    (hx : x ∈ (blowupLaurent ℂ r).grading d)
    (hne : (blowupLaurent ℂ r).presentation.coefficient j k x ≠ 0) :
    (j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1) = d := by
  let laur := blowupLaurent ℂ r
  let p := laur.presentation
  by_contra hdeg
  have h := p.coefficient_eq_zero j k d ((p.degreeEquiv d).symm ⟨x, hx⟩)
    (fun h => hdeg h.symm)
  rw [LinearEquiv.apply_symm_apply] at h
  exact hne h

/-- A scalar in a graded Laurent piece, sent through `σ`, is homogeneous of degree `(d,0)` in
the cone-bulk completion. -/
theorem sigma_mem_grading_of_laurent
    (r : ℤ) {A : Type*} [CommRing A]
    (grading : ℤ × ZMod 2 → Submodule ℤ A) [GradedRing grading]
    {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {B : Type*} [DecidableEq B]
    (curveDegree : M →+ ℤ) (bulkDegree : B → ℤ) (bulkParity : B → ZMod 2)
    (coeff : M → B → A → (blowupLaurent ℂ r).carrier)
    (coeff₀ : ℕ → ℤ → (blowupLaurent ℂ r).carrier →ₗ[ℂ] ℂ)
    (hcoeff₀ : coeff₀ = (blowupLaurent ℂ r).presentation.coefficient)
    (du : ℤ) (hdu : du = if Even r then -2 else -1)
    (hgrading : ∀ (w : ℤ × ZMod 2) (x : A), x ∈ grading w ↔
      ∀ (β : M) (ν : B) (z : ℕ) (k : ℤ),
        coeff₀ z k (coeff β ν x) ≠ 0 →
          curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧
            bulkParity ν = w.2)
    {M0 : M} {B0 : B} (hM0 : curveDegree M0 = 0) (hB0 : bulkDegree B0 = 0)
    (hP0 : bulkParity B0 = 0)
    (σ : (blowupLaurent ℂ r).carrier →+* A)
    (hσ : ∀ (β : M) (ν : B) (x : (blowupLaurent ℂ r).carrier),
      coeff β ν (σ x) = if β = M0 ∧ ν = B0 then x else 0)
    {d : ℤ} {x : (blowupLaurent ℂ r).carrier}
    (hx : x ∈ (blowupLaurent ℂ r).grading d) :
    σ x ∈ grading (d, 0) := by
  classical
  rw [hgrading]
  intro β ν z k hne
  rw [hσ β ν x] at hne
  by_cases h : β = M0 ∧ ν = B0
  · rw [if_pos h] at hne
    have hdeg := laurentGrading_degree_of_coefficient r d z k hx (by
      simpa [hcoeff₀] using hne)
    refine ⟨?_, ?_⟩
    · rw [h.1, h.2, hM0, hB0, hdu]
      simpa [mul_comm] using hdeg
    · rw [h.2, hP0]
  · rw [if_neg h] at hne
    simp at hne

/-- Diagonal endomorphism of the standard module `K → A` (right multiplication in each
coordinate). -/
noncomputable abbrev diagonalEnd (A : Type*) [Ring A] {K : Type*} [Fintype K]
    [DecidableEq K] (d : K → A) : Module.End A (K → A) :=
  (Pi.basisFun A K).constr ℕ (fun j => d j • Pi.basisFun A K j)

/-- The diagonal endomorphism multiplies each coordinate on the right by its diagonal entry. -/
theorem diagonalEnd_apply (A : Type*) [Ring A] {K : Type*} [Fintype K]
    [DecidableEq K] (d : K → A) (x : K → A) :
    diagonalEnd A d x = fun i => x i * d i := by
  funext i
  unfold diagonalEnd
  rw [Module.Basis.constr_apply_fintype, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.basisFun_apply, Pi.basisFun_repr]
  · intro j _ hji
    simp [Pi.basisFun_apply, Pi.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Composition of diagonal endomorphisms is the diagonal endomorphism of the product of
diagonal entries (in reverse order). -/
theorem diagonalEnd_mul (A : Type*) [Ring A] {K : Type*} [Fintype K]
    [DecidableEq K] (d e : K → A) :
    diagonalEnd A d * diagonalEnd A e = diagonalEnd A (fun i => e i * d i) := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [Module.End.mul_apply, diagonalEnd_apply]
  exact mul_assoc (x i) (e i) (d i)

/-- A diagonal endomorphism is a unit when every diagonal entry is a unit. -/
theorem diagonalEnd_isUnit (A : Type*) [Ring A] {K : Type*} [Fintype K]
    [DecidableEq K] {d : K → A} (hd : ∀ i, IsUnit (d i)) :
    IsUnit (diagonalEnd A d) := by
  refine ⟨⟨diagonalEnd A d, diagonalEnd A (fun i => Ring.inverse (d i)), ?_, ?_⟩, rfl⟩
  · rw [diagonalEnd_mul]
    have hfun : (fun i => Ring.inverse (d i) * d i) = fun _ => (1 : A) := by
      funext i
      exact Ring.inverse_mul_cancel (d i) (hd i)
    rw [hfun]
    apply LinearMap.ext
    intro x
    funext i
    change (diagonalEnd A (fun _ : K => (1 : A))) x i = x i
    rw [diagonalEnd_apply]
    simp
  · rw [diagonalEnd_mul]
    have hfun : (fun i => d i * Ring.inverse (d i)) = fun _ => (1 : A) := by
      funext i
      exact Ring.mul_inverse_cancel (d i) (hd i)
    rw [hfun]
    apply LinearMap.ext
    intro x
    funext i
    change (diagonalEnd A (fun _ : K => (1 : A))) x i = x i
    rw [diagonalEnd_apply]
    simp

/-- The inverse of a unit diagonal endomorphism. -/
theorem diagonalEnd_inverse (A : Type*) [Ring A] {K : Type*} [Fintype K]
    [DecidableEq K] {d : K → A} (hd : ∀ i, IsUnit (d i)) :
    Ring.inverse (diagonalEnd A d) = diagonalEnd A (fun i => Ring.inverse (d i)) := by
  apply ring_inverse_eq_of_mul_eq_one
  · rw [diagonalEnd_mul]
    have hfun : (fun i => Ring.inverse (d i) * d i) = fun _ => (1 : A) := by
      funext i
      exact Ring.inverse_mul_cancel (d i) (hd i)
    rw [hfun]
    apply LinearMap.ext
    intro x
    funext i
    change (diagonalEnd A (fun _ : K => (1 : A))) x i = x i
    rw [diagonalEnd_apply]
    simp
  · rw [diagonalEnd_mul]
    have hfun : (fun i => d i * Ring.inverse (d i)) = fun _ => (1 : A) := by
      funext i
      exact Ring.mul_inverse_cancel (d i) (hd i)
    rw [hfun]
    apply LinearMap.ext
    intro x
    funext i
    change (diagonalEnd A (fun _ : K => (1 : A))) x i = x i
    rw [diagonalEnd_apply]
    simp

/-- Shifted product grading on `K → A`. -/
noncomputable abbrev shiftedPiGrading (A : Type*) [Ring A] {ι : Type*} [AddGroup ι]
    {K : Type*} (grading : ι → Submodule ℤ A) (shift : K → ι) (w : ι) :
    AddSubgroup (K → A) :=
  (Submodule.pi Set.univ (fun i : K => grading (w - shift i))).toAddSubgroup

/-- A diagonal endomorphism whose entries sit in the appropriate shifted degrees is homogeneous
for the shifted product gradings. -/
theorem diagonalEnd_isHomogeneous (A : Type*) [Ring A] {ι : Type*} [AddCommGroup ι]
    [DecidableEq ι] {K : Type*} [Fintype K] [DecidableEq K]
    (grading : ι → Submodule ℤ A) [GradedRing grading]
    (d : K → A) (sSrc sDst : K → ι)
    (hd : ∀ i, d i ∈ grading (sSrc i - sDst i)) :
    LinearMap.IsHomogeneous (diagonalEnd A d)
      (shiftedPiGrading A grading sSrc) (shiftedPiGrading A grading sDst) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro w x hx
  change x ∈ AddSubgroup.pi Set.univ
    (fun i : K => (grading (w - sSrc i)).toAddSubgroup) at hx
  change (diagonalEnd A d) x ∈ AddSubgroup.pi Set.univ
    (fun i : K => (grading ((w + 0) - sDst i)).toAddSubgroup)
  rw [AddSubgroup.mem_pi] at hx ⊢
  intro i _
  rw [diagonalEnd_apply]
  have hxi : x i ∈ grading (w - sSrc i) := hx i (Set.mem_univ i)
  have hprod : x i * d i ∈ grading ((w - sSrc i) + (sSrc i - sDst i)) :=
    SetLike.mul_mem_graded hxi (hd i)
  have hdeg : (w - sSrc i) + (sSrc i - sDst i) = (w + 0) - sDst i := by abel
  rw [hdeg] at hprod
  exact hprod

/-- Multiplication by a scalar in `ℂ` does not change the degree of a monomial scale. -/
theorem blowupMonomial_degree_eq (r : ℤ) (k : ℤ) :
    k * (if Even r then (-2 : ℤ) else -1) =
      k * (if Even r then (-2 : ℤ) else -1) := rfl

/-- The arithmetic identity `stride * du = -2`. -/
theorem stride_mul_du (r : ℤ) :
    (if Even r then (1 : ℤ) else 2) * (if Even r then (-2 : ℤ) else -1) = -2 := by
  split_ifs <;> norm_num

/-- The source scale monomial has the required grading degree. -/
theorem sourceScaleDegree (r : ℤ) (l : ℕ) :
    ((if Even r then (1 : ℤ) else 2) * ((l : ℤ) + 1)) *
        (if Even r then (-2 : ℤ) else -1) = -(2 * ((l : ℤ) + 1)) := by
  calc
    ((if Even r then (1 : ℤ) else 2) * ((l : ℤ) + 1)) *
        (if Even r then (-2 : ℤ) else -1)
        = ((if Even r then (1 : ℤ) else 2) *
            (if Even r then (-2 : ℤ) else -1)) * ((l : ℤ) + 1) := by ring
    _ = (-2) * ((l : ℤ) + 1) := by rw [stride_mul_du]
    _ = -(2 * ((l : ℤ) + 1)) := by ring

/-- `centerAmplitudePower r hr` times the degree `du` of `a` equals `-r`. -/
theorem centerAmplitudePower_mul_du {r : ℕ} (hr : 2 ≤ r) :
    centerAmplitudePower r hr * (if Even (r : ℤ) then (-2 : ℤ) else -1) = -(r : ℤ) := by
  have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hram := ramificationIndex_natCast (r : ℤ) hrZ
  rw [centerAmplitudePower_def]
  by_cases he : Even (r : ℤ)
  · have hram' : (ramificationIndex (r : ℤ) hrZ : ℤ) = (r : ℤ) - 1 := by
      simpa [he] using hram
    rw [if_pos he, hram']
    have hpos : 0 < (r : ℤ) - 1 := by omega
    have hmul : ((r : ℤ) * ((r : ℤ) - 1)) / (2 * ((r : ℤ) - 1)) =
        (r : ℤ) / 2 := by
      simpa using Int.mul_ediv_mul_of_pos_left (a := (r : ℤ)) (b := (r : ℤ) - 1)
        (c := (2 : ℤ)) hpos
    rw [hmul]
    rcases he with ⟨k, hk⟩
    have h2 : 2 * ((r : ℤ) / 2) = (r : ℤ) := by omega
    omega
  · have hram' : (ramificationIndex (r : ℤ) hrZ : ℤ) = 2 * ((r : ℤ) - 1) := by
      simpa [he] using hram
    rw [if_neg he, hram']
    have hne : (2 * ((r : ℤ) - 1)) ≠ 0 := by omega
    have hnum : (r : ℤ) * (2 * ((r : ℤ) - 1)) = (r : ℤ) * (2 * ((r : ℤ) - 1)) := rfl
    calc
      ((r : ℤ) * (2 * ((r : ℤ) - 1))) / (2 * ((r : ℤ) - 1)) * -1
          = (r : ℤ) * -1 := by
            rw [Int.mul_ediv_cancel (r : ℤ) hne]
      _ = -(r : ℤ) := by ring

/-- Column-degree arithmetic for the exceptional columns. -/
theorem columnDegree_add_stride (r : ℕ) (l : Fin (r - 1)) (d : ℕ) :
    (2 * (l.val : ℤ) + (d : ℤ) + 2) +
      ((if Even (r : ℤ) then (1 : ℤ) else 2) * ((l.val : ℤ) + 1)) *
        (if Even (r : ℤ) then (-2 : ℤ) else -1) = (d : ℤ) := by
  rw [sourceScaleDegree]
  ring

/-- The unit of the blowup Laurent completion lies in degree zero. -/
theorem one_mem_blowupLaurent_grading (r : ℤ) :
    (1 : (blowupLaurent ℂ r).carrier) ∈ (blowupLaurent ℂ r).grading 0 :=
  (blowupLaurent ℂ r).presentation.one_mem

/-- A ring homomorphism sends the inverse of a unit to the inverse of its image. -/
theorem map_ring_inverse {R A : Type*} [CommRing R] [CommRing A] (σ : R →+* A)
    {x : R} (hx : IsUnit x) :
    Ring.inverse (σ x) = σ (Ring.inverse x) := by
  apply ring_inverse_eq_of_mul_eq_one
  · rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
  · rw [← map_mul, Ring.inverse_mul_cancel x hx, map_one]

/-- The inverse of a nonzero monomial has the opposite homogeneous degree. -/
theorem ring_inverse_blowupMonomial_mem_grading (r : ℤ) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    Ring.inverse (blowupMonomial r v k) ∈ (blowupLaurent ℂ r).grading
      (-(k * (if Even r then (-2 : ℤ) else -1))) := by
  rw [ring_inverse_blowupMonomial r hv k]
  have h := blowupMonomial_mem_grading r v⁻¹ (-k)
  convert h using 1
  ring

/-- The Laurent monomial `v a^k` in a presentation of a graded Laurent completion. -/
noncomputable abbrev presentationMonomial {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (v : ℂ) (k : ℤ) : K0 :=
  p.polynomialMap (LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.T k)

/-- Coefficient formula for a presentation monomial. -/
theorem presentationMonomial_coefficient {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (v : ℂ)
    (j : ℕ) (k l : ℤ) :
    p.coefficient j l (presentationMonomial p v k) =
      if j = 0 ∧ l = k then v else 0 := by
  let f : LaurentPolynomial (Polynomial ℂ) :=
    LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.T k
  have hcoeff : ∀ (l' : ℤ) (j' : ℕ), (f.coeff l').coeff j' ≠ 0 →
      (j' : ℤ) * 2 + l' * degA = k * degA := by
    intro l' j' hne
    have hcl : (f.coeff l') = if l' = k then Polynomial.C v else 0 := by
      by_cases hlk : l' = k
      · subst hlk
        simp [f]
      · have hk : ¬ k = l' := fun h' => hlk h'.symm
        simp [f, hlk, hk]
    by_cases hlk : l' = k
    · subst hlk
      rw [hcl, if_pos rfl, Polynomial.coeff_C] at hne
      have hj0 : j' = 0 := by
        by_contra h
        simp [h] at hne
      subst hj0
      simp
    · rw [hcl, if_neg hlk] at hne
      simp at hne
  have hhom := LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous
    p (k * degA) f hcoeff j l
  rw [hhom]
  have hcl : (f.coeff l) = if l = k then Polynomial.C v else 0 := by
    by_cases hlk : l = k
    · subst hlk
      simp [f]
    · have hk : ¬ k = l := fun h' => hlk h'.symm
      simp [f, hlk, hk]
  rw [hcl]
  by_cases hlk : l = k
  · subst hlk
    simp only [if_true, Polynomial.coeff_C]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  · simp [hlk]

/-- Product of two presentation monomials. -/
theorem presentationMonomial_mul {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (v w : ℂ) (k l : ℤ) :
    presentationMonomial p v k * presentationMonomial p w l =
      presentationMonomial p (v * w) (k + l) := by
  unfold presentationMonomial
  rw [← map_mul]
  congr 1
  calc
    (LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.T k) *
        (LaurentPolynomial.C (Polynomial.C w) * LaurentPolynomial.T l)
        = (LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.C (Polynomial.C w)) *
            (LaurentPolynomial.T k * LaurentPolynomial.T l) := by ring
    _ = LaurentPolynomial.C (Polynomial.C (v * w)) *
            LaurentPolynomial.T (k + l) := by
          rw [← LaurentPolynomial.T_add]
          simp [← map_mul]

/-- The monomial with value one and exponent zero is the ring unit. -/
theorem presentationMonomial_one {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) :
    presentationMonomial p 1 0 = 1 := by
  unfold presentationMonomial
  have h : LaurentPolynomial.C (Polynomial.C (1 : ℂ)) * LaurentPolynomial.T 0 = 1 := by
    simp
  rw [h, map_one]

/-- A nonzero presentation monomial is a unit. -/
theorem presentationMonomial_isUnit_of_ne_zero {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    IsUnit (presentationMonomial p v k) := by
  refine ⟨⟨presentationMonomial p v k, presentationMonomial p v⁻¹ (-k), ?_, ?_⟩, rfl⟩
  · rw [presentationMonomial_mul, mul_inv_cancel₀ hv]
    have hk : k + -k = 0 := by omega
    rw [hk]
    exact presentationMonomial_one p
  · rw [presentationMonomial_mul, inv_mul_cancel₀ hv]
    have hk : -k + k = 0 := by omega
    rw [hk]
    exact presentationMonomial_one p

/-- The inverse of a nonzero presentation monomial. -/
theorem presentationMonomial_inverse {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    Ring.inverse (presentationMonomial p v k) =
      presentationMonomial p v⁻¹ (-k) := by
  apply ring_inverse_eq_of_mul_eq_one
  · rw [presentationMonomial_mul, mul_inv_cancel₀ hv]
    have hk : k + -k = 0 := by omega
    rw [hk]
    exact presentationMonomial_one p
  · rw [presentationMonomial_mul, inv_mul_cancel₀ hv]
    have hk : -k + k = 0 := by omega
    rw [hk]
    exact presentationMonomial_one p

/-- A presentation monomial is homogeneous of degree `k` times `degA`. -/
theorem presentationMonomial_mem_grading {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (v : ℂ) (k : ℤ) :
    presentationMonomial p v k ∈ G (k * degA) := by
  apply laurent_mem_grading_of_coefficient p
  intro j l hne
  rw [presentationMonomial_coefficient hdegA p v j k l] at hne
  by_cases h : j = 0 ∧ l = k
  · rcases h with ⟨rfl, rfl⟩
    simp only [ite_true, ne_eq, not_false_eq_true] at hne
    norm_num
  · simp [h] at hne

/-- The inverse presentation monomial has the opposite homogeneous degree. -/
theorem presentationMonomial_inverse_mem_grading {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    Ring.inverse (presentationMonomial p v k) ∈ G (-(k * degA)) := by
  rw [presentationMonomial_inverse p hv k]
  have h := presentationMonomial_mem_grading hdegA p v⁻¹ (-k)
  convert h using 1
  ring

/-- Positive z-coefficients of a presentation monomial vanish. -/
theorem presentationMonomial_coeff_pos_z {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (v : ℂ) (t : ℤ)
    (z : ℕ) (k : ℤ) (hz : 0 < z) :
    p.coefficient z k (presentationMonomial p v t) = 0 := by
  rw [presentationMonomial_coefficient hdegA p v z t k]
  have hz0 : z ≠ 0 := Nat.ne_of_gt hz
  simp [hz0]

/-- Negative coefficients of a presentation grading determine the degree. -/
theorem presentation_grading_degree_of_coefficient {degA : ℤ}
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) {d : ℤ} {x : K0}
    (hx : x ∈ G d) {j : ℕ} {k : ℤ} (hne : p.coefficient j k x ≠ 0) :
    (j : ℤ) * 2 + k * degA = d := by
  by_contra hdeg
  have h := p.coefficient_eq_zero j k d ((p.degreeEquiv d).symm ⟨x, hx⟩)
    (fun h => hdeg h.symm)
  rw [LinearEquiv.apply_symm_apply] at h
  exact hne h

/-- Homogeneous diagonal data on the product module. -/
theorem diagonal_bundle {A : Type*} [Ring A] {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {K : Type*} [Fintype K] [DecidableEq K]
    (grading : ι → Submodule ℤ A) [GradedRing grading]
    (dS dT : K → A) (shG shS shT : K → ι)
    (hdS : ∀ i, dS i ∈ grading (shG i - shS i))
    (hdT : ∀ i, dT i ∈ grading (shG i - shT i))
    (huS : ∀ i, IsUnit (dS i)) (huT : ∀ i, IsUnit (dT i))
    (hdSinv : ∀ i, Ring.inverse (dS i) ∈ grading (shS i - shG i))
    (hdTinv : ∀ i, Ring.inverse (dT i) ∈ grading (shT i - shG i)) :
    IsUnit (diagonalEnd A dS) ∧ IsUnit (diagonalEnd A dT) ∧
      LinearMap.IsHomogeneous (diagonalEnd A dS)
        (shiftedPiGrading A grading shG) (shiftedPiGrading A grading shS) 0 ∧
      LinearMap.IsHomogeneous (diagonalEnd A dT)
        (shiftedPiGrading A grading shG) (shiftedPiGrading A grading shT) 0 ∧
      Ring.inverse (diagonalEnd A dS) = diagonalEnd A (fun i => Ring.inverse (dS i)) ∧
      Ring.inverse (diagonalEnd A dT) = diagonalEnd A (fun i => Ring.inverse (dT i)) ∧
      LinearMap.IsHomogeneous (Ring.inverse (diagonalEnd A dS))
        (shiftedPiGrading A grading shS) (shiftedPiGrading A grading shG) 0 ∧
      LinearMap.IsHomogeneous (Ring.inverse (diagonalEnd A dT))
        (shiftedPiGrading A grading shT) (shiftedPiGrading A grading shG) 0 := by
  have hSu : IsUnit (diagonalEnd A dS) := diagonalEnd_isUnit A huS
  have hTu : IsUnit (diagonalEnd A dT) := diagonalEnd_isUnit A huT
  have hSh : LinearMap.IsHomogeneous (diagonalEnd A dS)
      (shiftedPiGrading A grading shG) (shiftedPiGrading A grading shS) 0 :=
    diagonalEnd_isHomogeneous A grading dS shG shS hdS
  have hTh : LinearMap.IsHomogeneous (diagonalEnd A dT)
      (shiftedPiGrading A grading shG) (shiftedPiGrading A grading shT) 0 :=
    diagonalEnd_isHomogeneous A grading dT shG shT hdT
  have hSinveq : Ring.inverse (diagonalEnd A dS) =
      diagonalEnd A (fun i => Ring.inverse (dS i)) :=
    diagonalEnd_inverse A huS
  have hTinveq : Ring.inverse (diagonalEnd A dT) =
      diagonalEnd A (fun i => Ring.inverse (dT i)) :=
    diagonalEnd_inverse A huT
  have hSinvh : LinearMap.IsHomogeneous (Ring.inverse (diagonalEnd A dS))
      (shiftedPiGrading A grading shS) (shiftedPiGrading A grading shG) 0 := by
    rw [hSinveq]
    exact diagonalEnd_isHomogeneous A grading (fun i => Ring.inverse (dS i))
      shS shG hdSinv
  have hTinvh : LinearMap.IsHomogeneous (Ring.inverse (diagonalEnd A dT))
      (shiftedPiGrading A grading shT) (shiftedPiGrading A grading shG) 0 := by
    rw [hTinveq]
    exact diagonalEnd_isHomogeneous A grading (fun i => Ring.inverse (dT i))
      shT shG hdTinv
  exact ⟨hSu, hTu, hSh, hTh, hSinveq, hTinveq, hSinvh, hTinvh⟩
