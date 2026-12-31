module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coordinate_eq_zero_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

public section

open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The Laurent monomial `v * a^k` in the blowup Laurent completion. -/
noncomputable abbrev blowupMonomial (r : ℤ) (v : ℂ) (k : ℤ) :
    (blowupLaurent ℂ r).carrier :=
  (blowupLaurent ℂ r).presentation.polynomialMap
    (LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.T k)

/-- `v = 1` monomials are the images of the Laurent monomials `a^k`. -/
theorem blowupMonomial_one_eq (r : ℤ) (k : ℤ) :
    blowupMonomial r 1 k =
      (blowupLaurent ℂ r).presentation.polynomialMap (LaurentPolynomial.T k) := by
  unfold blowupMonomial
  simp

/-- The coefficient of `a^k` in a power of `a` in the blowup Laurent completion. -/
theorem blowupCoefficient_monomial_one (r : ℤ) (j : ℕ) (k l : ℤ) :
    (blowupLaurent ℂ r).presentation.coefficient j l (blowupMonomial r 1 k) =
      if j = 0 ∧ l = k then 1 else 0 := by
  let laur := blowupLaurent ℂ r
  let p := laur.presentation
  have hdegA : (if Even r then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> omega
  have h := coefficient_polynomialMap_monomial_mul_general hdegA p 0 k j l (1 : laur.carrier)
  have hm : p.polynomialMap
      (LaurentPolynomial.C (Polynomial.X ^ 0) * LaurentPolynomial.T k) =
      blowupMonomial r 1 k := by
    unfold blowupMonomial
    dsimp only [p, laur]
    simp
  rw [hm, mul_one] at h
  rw [h]
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, laurentCoefficient_one]
  have hsub : l - k = 0 ↔ l = k := sub_eq_zero
  simp [hsub]

/-- The coefficient of `z^j a^l` in the scalar monomial `v a^k`. -/
theorem blowupCoefficient_monomial (r : ℤ) (v : ℂ) (j : ℕ) (k l : ℤ) :
    (blowupLaurent ℂ r).presentation.coefficient j l (blowupMonomial r v k) =
      if j = 0 ∧ l = k then v else 0 := by
  let laur := blowupLaurent ℂ r
  let p := laur.presentation
  let degA : ℤ := if Even r then -2 else -1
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

/-- Product of two Laurent monomials. -/
theorem blowupMonomial_mul (r : ℤ) (v w : ℂ) (k l : ℤ) :
    blowupMonomial r v k * blowupMonomial r w l =
      blowupMonomial r (v * w) (k + l) := by
  unfold blowupMonomial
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

/-- The monomial `a` is a unit; its inverse is `a⁻¹`. -/
theorem isUnit_blowupMonomial_one_one (r : ℤ) :
    IsUnit (blowupMonomial r 1 1) := by
  refine ⟨⟨blowupMonomial r 1 1, blowupMonomial r 1 (-1), ?_, ?_⟩, rfl⟩
  · rw [blowupMonomial_mul]
    have h0 : (1 : ℂ) * 1 = 1 := by norm_num
    have hk : (1 : ℤ) + -1 = 0 := by omega
    rw [h0, hk]
    unfold blowupMonomial
    simp
  · rw [blowupMonomial_mul]
    have h0 : (1 : ℂ) * 1 = 1 := by norm_num
    have hk : (-1 : ℤ) + 1 = 0 := by omega
    rw [h0, hk]
    unfold blowupMonomial
    simp

/-- Product of two elements of the Laurent order filtration lies in the sum of the levels. -/
theorem blowupOrderFiltration_mul (r : ℤ) {m n : ℤ}
    {x y : (blowupLaurent ℂ r).carrier}
    (hx : x ∈ laurentOrderFiltration (blowupLaurent ℂ r) m)
    (hy : y ∈ laurentOrderFiltration (blowupLaurent ℂ r) n) :
    x * y ∈ laurentOrderFiltration (blowupLaurent ℂ r) (m + n) := by
  rw [mem_laurentOrderFiltration_iff] at hx hy ⊢
  intro j k hk
  have hmul := (laurentCoefficient_mul (if Even r then -2 else -1)
    (blowupLaurent ℂ r) x y j k).2
  rw [hmul]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  apply Finset.sum_eq_zero
  intro q _
  by_cases ha : a < m
  · rw [hx q.1 a ha, zero_mul]
  · have hka : k - a < n := by omega
    rw [hy q.2 (k - a) hka, mul_zero]

/-- Multiplication by the monomial `a^k` shifts the order filtration. -/
theorem blowupCoefficient_monomial_one_mul (r : ℤ) (j : ℕ) (k l : ℤ)
    (x : (blowupLaurent ℂ r).carrier) :
    (blowupLaurent ℂ r).presentation.coefficient j l (blowupMonomial r 1 k * x) =
      (blowupLaurent ℂ r).presentation.coefficient j (l - k) x := by
  let laur := blowupLaurent ℂ r
  let p := laur.presentation
  have hdegA : (if Even r then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> omega
  have h := coefficient_polynomialMap_monomial_mul_general hdegA p 0 k j l x
  have hm : p.polynomialMap
      (LaurentPolynomial.C (Polynomial.X ^ 0) * LaurentPolynomial.T k) =
      blowupMonomial r 1 k := by
    unfold blowupMonomial
    dsimp only [p, laur]
    simp
  rw [hm] at h
  simpa using h

/-- The monomial `a^k` has order at least `k`. -/
theorem blowupMonomial_one_mem_order (r : ℤ) (k : ℤ) :
    blowupMonomial r 1 k ∈ laurentOrderFiltration (blowupLaurent ℂ r) k := by
  rw [mem_laurentOrderFiltration_iff]
  intro j l hl
  rw [blowupCoefficient_monomial_one]
  have hlk : l ≠ k := by omega
  simp [hlk]

/-- Multiplying an element of order `m` by `a^k` gives order at least `m + k`. -/
theorem blowupMonomial_one_mul_mem_order (r : ℤ) (k : ℤ) {m : ℤ}
    {x : (blowupLaurent ℂ r).carrier}
    (hx : x ∈ laurentOrderFiltration (blowupLaurent ℂ r) m) :
    blowupMonomial r 1 k * x ∈
      laurentOrderFiltration (blowupLaurent ℂ r) (m + k) := by
  rw [mem_laurentOrderFiltration_iff] at hx ⊢
  intro j l hl
  rw [blowupCoefficient_monomial_one_mul]
  exact hx j (l - k) (by omega)

/-- Multiplying an element of order at least `0` by `a^k` decreases the order by `k`. -/
theorem blowupMonomial_one_mul_mem_order_of_zero (r : ℤ) (k : ℤ)
    {x : (blowupLaurent ℂ r).carrier}
    (hx : x ∈ laurentOrderFiltration (blowupLaurent ℂ r) 0) :
    blowupMonomial r 1 (-k) * x ∈ laurentOrderFiltration (blowupLaurent ℂ r) (-k) := by
  have h := blowupMonomial_one_mul_mem_order r (-k) hx
  rwa [zero_add] at h

/-- `a^k * a^(-k) = 1`. -/
theorem blowupMonomial_one_mul_neg (r : ℤ) (k : ℤ) :
    blowupMonomial r 1 k * blowupMonomial r 1 (-k) = 1 := by
  rw [blowupMonomial_mul]
  have h1 : (1 : ℂ) * 1 = 1 := by norm_num
  have h2 : k + -k = 0 := by omega
  rw [h1, h2]
  unfold blowupMonomial
  simp

/-- Powers of the monomial `a`. -/
theorem blowupMonomial_one_pow (r : ℤ) (p : ℕ) :
    (blowupMonomial r 1 1) ^ p = blowupMonomial r 1 (p : ℤ) := by
  induction p with
  | zero =>
      unfold blowupMonomial
      simp
  | succ p ih =>
      rw [pow_succ, ih, blowupMonomial_mul]
      have h1 : (1 : ℂ) * 1 = 1 := by norm_num
      have h2 : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by push_cast; rfl
      rw [h1, h2]

/-- The monomial `a^p` lies in the homogeneous grading piece of degree `p` times the degree
of `a`. -/
theorem blowupMonomial_one_mem_grading (r : ℤ) (p : ℕ) :
    blowupMonomial r 1 (p : ℤ) ∈
      (blowupLaurent ℂ r).grading
        ((p : ℤ) * (if Even r then (-2 : ℤ) else -1)) := by
  let laur := blowupLaurent ℂ r
  let p0 := laur.presentation
  apply laurent_mem_grading_of_coefficient p0
  intro j k hne
  rw [blowupCoefficient_monomial_one] at hne
  by_cases h : j = 0 ∧ k = (p : ℤ)
  · rcases h with ⟨rfl, rfl⟩
    simp only [ite_true, one_ne_zero, not_true_eq_false] at hne
    norm_num
  · simp [h] at hne

/-- The order filtration on each homogeneous Laurent piece is complete and separated. -/
theorem blowupOrderFiltration_isCompleteFiltration (r : ℤ) (w : ℤ) :
    TauCeti.IsCompleteFiltration (fun n : ℕ =>
      (laurentOrderFiltration (blowupLaurent ℂ r) (n : ℤ)).comap
        ((blowupLaurent ℂ r).grading w).subtype) := by
  let laur := blowupLaurent ℂ r
  let degA : ℤ := if Even r then -2 else -1
  let p := laur.presentation
  let GL : ℤ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun w =>
    { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = w}
      add_mem' := fun {f g} hf hg k j hne => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
        by_cases h1 : (f.coeff k).coeff j = 0
        · rw [h1, zero_add] at hne; exact hg k j hne
        · exact hf k j h1
      zero_mem' := fun k j hne => by simp at hne
      smul_mem' := fun r {f} hf k j hne => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          AddMonoidAlgebra.coeff_smul_apply] at hne
        exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }
  let IL : ℕ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun n =>
    { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
      add_mem' := fun {f g} hf hg k hk => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
      zero_mem' := fun k _ => by simp
      smul_mem' := fun r {f} hf k hk => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }
  let hIL : Antitone IL := fun _ _ hnm _ hx k hk =>
    hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm))
  let KL : ∀ w : ℤ, ℕ → Submodule ℂ (GL w) := fun w n => (IL n).comap (GL w).subtype
  let hKL : ∀ w : ℤ, Antitone (KL w) := fun w _ _ hnm =>
    Submodule.comap_mono (hIL hnm)
  let T : TauCeti.ModuleTower ℂ :=
    TauCeti.ModuleTower.quotients (M := ↥(GL w)) (KL w) (hKL w)
  let e : ↥(laur.grading w) ≃ₗ[ℂ] T.lim := (p.degreeEquiv w).symm
  have hlim : TauCeti.IsCompleteFiltration fun n : ℕ => T.limFiltration (n + 1) :=
    (TauCeti.ModuleTower.isCompleteFiltration_lim T).comp_add_right 1
  have hcomap : TauCeti.IsCompleteFiltration
      (fun n : ℕ => (T.limFiltration (n + 1)).comap (e : ↥(laur.grading w) →ₗ[ℂ] T.lim)) :=
    hlim.comap_linearEquiv e
  have hEq : ∀ n : ℕ,
      (T.limFiltration (n + 1)).comap (e : ↥(laur.grading w) →ₗ[ℂ] T.lim) =
        (laurentOrderFiltration laur (n : ℤ)).comap (laur.grading w).subtype := by
    intro n
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap,
      TauCeti.ModuleTower.limFiltration_succ, LinearMap.mem_ker]
    change T.limπ n (e x) = 0 ↔
      (x : laur.1) ∈ laurentOrderFiltration laur (n : ℤ)
    rw [TauCeti.ModuleTower.limπ_apply]
    have hcoord := LaurentCompletionPresentation.coordinate_eq_zero_iff p w x n
    change ((p.degreeEquiv w).symm x).1 n = 0 ↔ _
    rw [hcoord, mem_laurentOrderFiltration_iff]
  rw [show (fun n : ℕ =>
      (laurentOrderFiltration (blowupLaurent ℂ r) (n : ℤ)).comap
        ((blowupLaurent ℂ r).grading w).subtype) =
      (fun n : ℕ =>
      (laurentOrderFiltration laur (n : ℤ)).comap (laur.grading w).subtype) from rfl]
  convert hcomap using 1
  funext n
  exact (hEq n).symm

/-- Passing a complete complex filtration to its underlying integer filtration. -/
theorem isCompleteFiltration_restrictScalars {M : Type*} [AddCommGroup M] [Module ℂ M]
    {F : ℕ → Submodule ℂ M} (hF : TauCeti.IsCompleteFiltration F) :
    TauCeti.IsCompleteFiltration (fun n => (F n).restrictScalars ℤ) :=
  { antitone := fun a b hab x hx => hF.antitone hab hx
    eq_zero_of_forall_mem := hF.eq_zero_of_forall_mem
    exists_limit := hF.exists_limit }
/-- The four Laurent-plus conclusions: the plus Order filtration is complete, separated,
multiplicative and graded; its ideals are two-sided and principal generated by powers of
the monomial `a`; and `a` is a unit in the blowup Laurent completion. -/
theorem laurentPlus_clauses (r : ℤ)
    (Rplus : Subring (blowupLaurent ℂ r).carrier)
    (hRplus : ∀ x : (blowupLaurent ℂ r).carrier,
      x ∈ Rplus ↔ x ∈ laurentOrderFiltration (blowupLaurent ℂ r) 0)
    (uplus : Rplus) (huplus : uplus.val = blowupMonomial r 1 1)
    (Jplus : ℕ → Ideal Rplus)
    (hJplus : ∀ (p : ℕ) (x : Rplus),
      x ∈ Jplus p ↔ ∀ (z : ℕ) (k : ℤ), k < (p : ℤ) →
        (blowupLaurent ℂ r).presentation.coefficient z k x.val = 0)
    (gradingplus : ℤ × ZMod 2 → Submodule ℤ Rplus) [GradedRing gradingplus]
    (hgradingplus : ∀ (w : ℤ × ZMod 2) (x : Rplus),
      x ∈ gradingplus w ↔
        (if w.2 = 0 then x.val ∈ (blowupLaurent ℂ r).grading w.1 else x = 0)) :
    HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing.completeSeparatedFilteredGradedRing
        Rplus gradingplus Jplus ∧
      (∀ p, (Jplus p).IsTwoSided) ∧
      (∀ p, Jplus p = Ideal.span {uplus ^ p}) ∧
      IsUnit (blowupMonomial r 1 1) := by
  classical
  let laur := blowupLaurent ℂ r
  let coeff : ℕ → ℤ → laur.carrier →ₗ[ℂ] ℂ := laur.presentation.coefficient
  have hJ_order : ∀ (p : ℕ) (x : Rplus),
      x ∈ Jplus p ↔ x.val ∈ laurentOrderFiltration laur (p : ℤ) := by
    intro p x
    rw [hJplus p x]
    exact (mem_laurentOrderFiltration_iff laur (p : ℤ) x.val).symm
  have huval : ∀ p : ℕ, (uplus ^ p).val = blowupMonomial r 1 (p : ℤ) := by
    intro p
    calc
      (uplus ^ p).val = uplus.val ^ p := by simp
      _ = (blowupMonomial r 1 1) ^ p := by rw [huplus]
      _ = blowupMonomial r 1 (p : ℤ) := blowupMonomial_one_pow r p
  have hspan : ∀ p : ℕ, Jplus p = Ideal.span {uplus ^ p} := by
    intro p
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_span_singleton']
      let yval : laur.carrier := blowupMonomial r 1 (-(p : ℤ)) * x.val
      have hy0 : yval ∈ laurentOrderFiltration laur 0 := by
        rw [mem_laurentOrderFiltration_iff]
        intro j l hl
        dsimp only [yval]
        rw [blowupCoefficient_monomial_one_mul]
        have hxord : x.val ∈ laurentOrderFiltration laur (p : ℤ) :=
          (hJ_order p x).mp hx
        rw [mem_laurentOrderFiltration_iff] at hxord
        apply hxord j (l - -(p : ℤ))
        omega
      let y : Rplus := ⟨yval, (hRplus yval).mpr hy0⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      show y.val * (uplus ^ p).val = x.val
      rw [huval p]
      dsimp only [y, yval]
      have hmul1 : blowupMonomial r 1 (-(p : ℤ)) * blowupMonomial r 1 (p : ℤ) = 1 := by
        simpa using blowupMonomial_one_mul_neg r (-(p : ℤ))
      calc
        (blowupMonomial r 1 (-(p : ℤ)) * x.val) * blowupMonomial r 1 (p : ℤ)
            = (blowupMonomial r 1 (-(p : ℤ)) * blowupMonomial r 1 (p : ℤ)) * x.val := by
              ring
        _ = 1 * x.val := by rw [hmul1]
        _ = x.val := by rw [one_mul]
    · apply Ideal.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change uplus ^ p ∈ Jplus p
      rw [hJ_order p]
      rw [huval p]
      rw [mem_laurentOrderFiltration_iff]
      intro j l hl
      rw [blowupCoefficient_monomial_one]
      have hlp : l ≠ (p : ℤ) := by omega
      simp [hlp]
  have hhomog : ∀ p, (Jplus p).IsHomogeneous gradingplus := by
    intro p
    rw [hspan p]
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨((p : ℤ) * (if Even r then (-2 : ℤ) else -1), (0 : ZMod 2)), ?_⟩
    rw [hgradingplus]
    simp only [Prod.snd, if_true]
    rw [huval p]
    exact blowupMonomial_one_mem_grading r p
  refine ⟨?_, ?_, hspan, isUnit_blowupMonomial_one_one r⟩
  · -- completeness, separation, multiplicativity, homogeneity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Jplus 0 = top
      apply top_unique
      intro x _
      rw [hJ_order 0 x]
      exact (hRplus x.val).mp x.property
    · -- antitone
      intro m n hmn x hx
      rw [hJ_order m x]
      rw [hJ_order n x] at hx
      rw [mem_laurentOrderFiltration_iff] at hx ⊢
      intro z k hk
      exact hx z k (lt_of_lt_of_le hk (Nat.cast_le.mpr hmn))
    · -- multiplicative
      intro i j
      refine Ideal.mul_le.mpr fun x hx y hy => ?_
      rw [hJ_order (i + j) (x * y)]
      change x.val * y.val ∈ laurentOrderFiltration laur ((i + j : ℕ) : ℤ)
      rw [Nat.cast_add]
      exact blowupOrderFiltration_mul r ((hJ_order i x).mp hx) ((hJ_order j y).mp hy)
    · exact hhomog
    · -- completeness on each homogeneous piece
      intro w
      by_cases hw : w.2 = 0
      · -- parity zero: transport the complete order filtration through the subtype inclusion
        let Fla : ℕ → Submodule ℤ ↥(laur.grading w.1) := fun n =>
          ((laurentOrderFiltration laur (n : ℤ)).comap (laur.grading w.1).subtype).restrictScalars ℤ
        have hFa : TauCeti.IsCompleteFiltration Fla := by
          have hC : TauCeti.IsCompleteFiltration (fun n : ℕ =>
              (laurentOrderFiltration laur (n : ℤ)).comap (laur.grading w.1).subtype) :=
            blowupOrderFiltration_isCompleteFiltration r w.1
          exact isCompleteFiltration_restrictScalars hC
        let ι : ↥(gradingplus w) →ₗ[ℤ] ↥(laur.grading w.1) :=
          { toFun := fun x =>
              ⟨x.val.val, by
                have hx := (hgradingplus w x.val).mp x.property
                simpa [hw] using hx⟩
            map_add' := fun a b => Subtype.ext rfl
            map_smul' := fun a b => Subtype.ext rfl }
        have hinj : Function.Injective ι := by
          intro a b h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : ↥(laur.grading w.1) => z.val) h
        have hrange : Fla 0 ≤ LinearMap.range ι := by
          intro y hy
          have hy0 : y.val ∈ laurentOrderFiltration laur 0 := hy
          let yplus : Rplus := ⟨y.val, (hRplus y.val).mpr hy0⟩
          refine ⟨⟨yplus, ?_⟩, ?_⟩
          · rw [hgradingplus w yplus]
            simp only [Prod.snd, hw, if_true]
            exact y.property
          · apply Subtype.ext
            rfl
        have hcomap_ι : TauCeti.IsCompleteFiltration
            (fun n : ℕ => (Fla n).comap ι) := hFa.comap ι hinj hrange
        have hEqfun :
            (fun n : ℕ => (Fla n).comap ι) =
              (fun n : ℕ =>
                (Submodule.restrictScalars ℤ (Jplus n : Submodule Rplus Rplus)).comap
                  (gradingplus w).subtype) := by
          funext n
          ext x
          rw [Submodule.mem_comap, Submodule.mem_comap]
          change (ι x).val ∈ laurentOrderFiltration laur (n : ℤ) ↔ x.val ∈ Jplus n
          rw [hJ_order n x]
          rfl
        rw [← hEqfun]
        exact hcomap_ι
      · -- odd parity: the homogeneous piece is zero
        have hzero : ∀ x : Rplus, x ∈ gradingplus w → x = 0 := by
          intro x hx
          have h := (hgradingplus w x).mp hx
          have h2 : ¬ w.2 = 0 := hw
          simpa [h2] using h
        have hsub : Subsingleton ↥(gradingplus w) := by
          refine ⟨fun a b => Subtype.ext ?_⟩
          have ha : (a : Rplus) = 0 := hzero a.val a.property
          have hb : (b : Rplus) = 0 := hzero b.val b.property
          rw [ha, hb]
        haveI : Subsingleton ↥(gradingplus w) := hsub
        refine ⟨?_, ?_, ?_⟩
        · intro a b hab x hx
          have hx0 : x = 0 := Subsingleton.elim x 0
          rw [hx0]
          exact Submodule.zero_mem _
        · intro x _
          exact Subsingleton.elim x 0
        · intro x _
          refine ⟨0, fun n => ?_⟩
          have hx : (0 : ↥(gradingplus w)) - x n = 0 := Subsingleton.elim _ _
          rw [hx]
          exact Submodule.zero_mem _
  · intro p
    exact ⟨fun {a} b ha => by
      have hba : b * a ∈ Jplus p := Ideal.mul_mem_left (Jplus p) b ha
      rwa [mul_comm] at hba⟩
