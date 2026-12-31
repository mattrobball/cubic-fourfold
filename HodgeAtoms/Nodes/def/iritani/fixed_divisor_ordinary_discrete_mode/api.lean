module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_module_pole_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_mode_coefficients

public section

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The nonnegative and negative modes read from the normal-coordinate data, over
an abstract central coefficient ring. -/
private theorem moduleModes {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (rat : ℚ →+* R) (z : Rˣ) (exceptional : Option R)
    (p : ℕ →₀ M) (a : ℕ+ →₀ M) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℚ E := (incl.comp rat).toAlgebra
    let Z := Units.map incl.toMonoidHom z
    let data := fixedDivisorModulePoleCoordinates exceptional p a
    let w : ℕ → R := fun n => exceptional.elim (-((n : R) * (z : R))) (fun d => (n : R) * (z : R) + d)
    let sign : M → M := fun m => exceptional.elim (-m) (fun _ => m)
    (∀ n : ℕ, ((fixedDivisorDiscreteModes Z data.1 data.2).coeff (n : ℤ)).snd =
      ((((z⁻¹ : Rˣ) : R)) ^ n * rat (n.factorial : ℚ)⁻¹) •
        (p.sum (fun i m => (w n) ^ i • m) +
          a.sum (fun k m => (((z⁻¹ : Rˣ) : R) * rat ((n : ℚ) + k.val)⁻¹) • sign m))) ∧
    ∀ k : ℕ+, ((fixedDivisorDiscreteModes Z data.1 data.2).coeff (-(k.val : ℤ))).snd =
      (((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1)) • sign (a k) := by
  intro E incl Z data w sign
  let : Algebra ℚ E := (incl.comp rat).toAlgebra
  have hZ : (Z : E) = incl (z : R) := rfl
  have hZinv : ((Z⁻¹ : Eˣ) : E) = incl ((z⁻¹ : Rˣ) : R) := rfl
  have hrat : ∀ q : ℚ, algebraMap ℚ E q = incl (rat q) := fun _ => rfl
  have hsnd : ∀ (x : TrivSqZeroExt R M) (r : R),
      (x * TrivSqZeroExt.inlHom R M r).snd = r • x.snd := by
    intro x r
    change (x * TrivSqZeroExt.inl r).snd = r • x.snd
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero,
      zero_add, op_smul_eq_smul]
  have hresidue : ∀ k : ℕ+, (data.2 k).snd = sign (a k) ∧
      data.2 k = TrivSqZeroExt.inr (sign (a k)) := by
    intro k
    have h := (fixedDivisorModulePoleCoordinates_eq exceptional p a).2 k
    cases exceptional with
    | none =>
      have h' : data.2 k = -(TrivSqZeroExt.inr (a k)) := h
      rw [h', ← TrivSqZeroExt.inr_neg]
      exact ⟨TrivSqZeroExt.snd_inr _ _, rfl⟩
    | some d =>
      have h' : data.2 k = TrivSqZeroExt.inr (a k) := h
      rw [h']
      exact ⟨TrivSqZeroExt.snd_inr _ _, rfl⟩
  have heval : ∀ n : ℕ, (data.1.eval ((n : E) * (Z : E))).snd = p.sum (fun i m => (w n) ^ i • m) := by
    intro n
    let embedded : Polynomial E := AddMonoidAlgebra.ofCoeff
      (p.mapRange (TrivSqZeroExt.inrHom R M) (TrivSqZeroExt.inrHom R M).map_zero)
    have h1 : data.1.eval ((n : E) * (Z : E)) = embedded.eval (incl (w n)) := by
      have hdata := (fixedDivisorModulePoleCoordinates_eq exceptional p a).1
      cases exceptional with
      | none =>
        have h : data.1 = embedded.comp (-Polynomial.X) := hdata
        rw [h, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hZ]
        congr 1
        simp [w]
      | some d =>
        have h : data.1 = embedded.comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl d)) := hdata
        rw [h, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hZ]
        congr 1
        change _ = incl ((n : R) * (z : R) + d)
        rw [map_add, map_mul, map_natCast]
        rfl
    have h2 : embedded.eval (incl (w n)) =
        p.sum (fun i m => TrivSqZeroExt.inr m * (incl (w n)) ^ i) := by
      rw [Polynomial.eval_eq_sum]
      change (embedded.coeff.sum fun e c => c * incl (w n) ^ e) =
        p.sum fun i m => TrivSqZeroExt.inr m * incl (w n) ^ i
      exact Finsupp.sum_mapRange_index (hf := (TrivSqZeroExt.inrHom R M).map_zero)
        (fun _ => zero_mul _)
    rw [h1, h2, Finsupp.sum, Finsupp.sum, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, hsnd, TrivSqZeroExt.snd_inr]
  have coefficients := fixedDivisorDiscreteModeCoefficients Z data.1 data.2
  refine ⟨fun n => ?_, fun k => ?_⟩
  · have hsum : data.2.sum (fun k b => b * ((Z⁻¹ : Eˣ) : E) * algebraMap ℚ E ((n : ℚ) + k.val)⁻¹) =
        a.sum (fun k m => TrivSqZeroExt.inr (sign m) *
          incl (((z⁻¹ : Rˣ) : R) * rat ((n : ℚ) + k.val)⁻¹)) := by
      have hsupport : data.2.support ⊆ a.support := by
        intro k hk
        rw [Finsupp.mem_support_iff] at hk ⊢
        intro h0
        apply hk
        rw [(hresidue k).2, h0]
        cases exceptional <;> simp [sign]
      rw [Finsupp.sum_of_support_subset data.2 hsupport _ (fun _ _ => by rw [zero_mul, zero_mul]),
        Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hresidue k).2, hZinv, hrat, mul_assoc, ← map_mul]
    rw [coefficients.1 n, hsum, hZinv, hrat, mul_assoc, ← map_pow, ← map_mul, hsnd,
      TrivSqZeroExt.snd_add, heval, Finsupp.sum, Finsupp.sum, TrivSqZeroExt.snd_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsnd, TrivSqZeroExt.snd_inr]
  · have h : (((k.val - 1).factorial : E)) * (-(Z : E)) ^ (k.val - 1) =
        incl (((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1)) := by
      rw [map_mul, map_pow, map_neg, map_natCast, hZ]
    rw [coefficients.2 k, mul_assoc, h, hsnd, (hresidue k).1]

/-- The nonnegative modes, and the single residue in each negative degree. -/
theorem fixedDivisorOrdinaryDiscreteMode_coefficients (F : Type) [TopologicalSpace F] :
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (exceptional : Option (Subalgebra.center ℂ A)) (p : Polynomial A) (a : ℕ+ →₀ A),
      let sign : A := exceptional.elim (-1) (fun _ => 1)
      (∀ n : ℕ, fixedDivisorOrdinaryDiscreteMode F exceptional p a (n : ℤ) =
        LaurentPolynomial.T (-(n : ℤ)) * algebraMap ℂ A (n.factorial : ℂ)⁻¹ *
          (p.eval (exceptional.elim (-((n : A) * LaurentPolynomial.T 1))
              (fun d => (n : A) * LaurentPolynomial.T 1 + d.val)) +
            a.sum (fun k m => LaurentPolynomial.T (-1) *
              algebraMap ℂ A ((n : ℂ) + k.val)⁻¹ * (sign * m)))) ∧
      ∀ k : ℕ+, fixedDivisorOrdinaryDiscreteMode F exceptional p a (-(k.val : ℤ)) =
        ((k.val - 1).factorial : A) * (-(LaurentPolynomial.T 1 : A)) ^ (k.val - 1) *
          (sign * a k) := by
  intro A exceptional p a sign
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  let left : Module R A := Module.compHom A scalar
  let right : Module Rᵐᵒᵖ A := Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  let symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let power (i : ℤ) : R := ⟨LaurentPolynomial.T i,
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T i b).eq.symm⟩
  let z : Rˣ := ⟨power 1, power (-1),
    Subtype.ext (by change (LaurentPolynomial.T 1 : A) * LaurentPolynomial.T (-1) = 1; rw [← LaurentPolynomial.T_add]; norm_num),
    Subtype.ext (by change (LaurentPolynomial.T (-1) : A) * LaurentPolynomial.T 1 = 1; rw [← LaurentPolynomial.T_add]; norm_num)⟩
  let rat : ℚ →+* R := (algebraMap ℂ R).comp (algebraMap ℚ ℂ)
  have modes := moduleModes (R := R) (M := A) rat z exceptional (AddMonoidAlgebra.coeff p) a
  have hmode : ∀ i : ℤ, fixedDivisorOrdinaryDiscreteMode F exceptional p a i =
      (let E := TrivSqZeroExt R A
       let incl := TrivSqZeroExt.inlHom R A
       letI : Algebra ℚ E := (incl.comp rat).toAlgebra
       let data := fixedDivisorModulePoleCoordinates exceptional (AddMonoidAlgebra.coeff p) a
       TrivSqZeroExt.snd (R := R) (M := A)
         ((fixedDivisorDiscreteModes (Units.map incl.toMonoidHom z) data.1 data.2).coeff i)) :=
    fun _ => rfl
  have hsmul : ∀ (r : R) (m : A),
      @HSMul.hSMul R A A (@instHSMul R A left.toSMul) r m = r.val * m := fun _ _ => rfl
  have hratC : ∀ q : ℚ, (rat q).val = algebraMap ℂ A (q : ℂ) := by
    intro q
    change algebraMap ℂ A (algebraMap ℚ ℂ q) = _
    rw [eq_ratCast]
  have hsign : ∀ m : A, exceptional.elim (-m) (fun _ => m) = sign * m := by
    intro m
    cases exceptional with
    | none => exact (neg_one_mul m).symm
    | some d => exact (one_mul m).symm
  have hzinv : (((z⁻¹ : Rˣ) : R)).val = LaurentPolynomial.T (-1) := rfl
  refine ⟨fun n => ?_, fun k => ?_⟩
  · have hw : (exceptional.elim (-((n : R) * (z : R))) (fun d => (n : R) * (z : R) + d)).val =
        exceptional.elim (-((n : A) * LaurentPolynomial.T 1))
          (fun d => (n : A) * LaurentPolynomial.T 1 + d.val) := by
      cases exceptional <;> rfl
    have hT : (LaurentPolynomial.T (-1) : A) ^ n = LaurentPolynomial.T (-(n : ℤ)) := by
      rw [LaurentPolynomial.T_pow, mul_neg_one]
    rw [hmode]
    refine (modes.1 n).trans ?_
    rw [hsmul]
    congr 1
    · change (((z⁻¹ : Rˣ) : R)).val ^ n * (rat (n.factorial : ℚ)⁻¹).val = _
      rw [hzinv, hratC, hT, Rat.cast_inv, Rat.cast_natCast]
    · congr 1
      · rw [Polynomial.eval_eq_sum, ← hw, Polynomial.sum_def, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsmul, SubmonoidClass.coe_pow]
        exact ((Subalgebra.mem_center_iff.mp (pow_mem (SetLike.coe_mem _) i)) _).symm
      · refine Finsupp.sum_congr fun k _ => ?_
        dsimp only
        rw [hsmul]
        change (((z⁻¹ : Rˣ) : R)).val * (rat ((n : ℚ) + k.val)⁻¹).val * _ = _
        rw [hzinv, hratC, hsign, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast]
  · rw [hmode]
    refine (modes.2 k).trans ?_
    dsimp only
    rw [hsmul, hsign]
    rfl

end HodgeAtoms
