module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped DirectSum

set_option cleanup.letToHave false in
/-- The reflection `z ↦ -z` on a graded Laurent completion, read off coefficientwise on the
homogeneous quotient tower. -/
@[blueprint "laurent_scalar_reflection"]
theorem laurentScalarReflection_exists (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ reflect : laur.1 →ₐ[ℂ] laur.1,
      (∀ (w : ℤ) (x : laur.1), x ∈ laur.2.2.2.1 w → reflect x ∈ laur.2.2.2.1 w) ∧
      (∀ (j : ℕ) (k : ℤ) (f : laur.1),
        laur.2.2.2.2.1.2.2 j k (reflect f) = (-1 : ℂ) ^ j * laur.2.2.2.2.1.2.2 j k f) ∧
      reflect (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) =
        -(laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ∧
      reflect (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1)) =
        laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  set p := laur.2.2.2.2 with hp_def
  -- The homogeneous pieces and filtration of Laurent polynomials, copied from the
  -- presentation so the quotient tower below is definitionally the presentation tower.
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
  let KL : ∀ w : ℤ, ℕ → Submodule ℂ (GL w) := fun w n => (IL n).comap (GL w).subtype
  have hKL : ∀ w : ℤ, Antitone (KL w) := by
    intro w a b hab x hx
    exact fun k hk => hx k (lt_of_lt_of_le hk (by exact_mod_cast hab))
  -- The raw coefficientwise multiplier map on Laurent polynomials.
  let Draw : (ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) →
      (LaurentPolynomial (Polynomial ℂ) →ₗ[ℂ] LaurentPolynomial (Polynomial ℂ)) :=
    fun E =>
      { toFun := fun f => AddMonoidAlgebra.ofCoeff
          ((Finsupp.lsum ℂ (fun k => (Finsupp.lsingle k).comp (E k))) f.coeff)
        map_add' := fun f g => by
          simp [AddMonoidAlgebra.coeff_add, map_add, AddMonoidAlgebra.ofCoeff_add]
        map_smul' := fun r f => by
          simp [AddMonoidAlgebra.coeff_smul, map_smul] }
  have hcoeff : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (f : LaurentPolynomial (Polynomial ℂ)) (k : ℤ),
      (Draw E f).coeff k = E k (f.coeff k) := by
    intro E f k
    have h1 : (Draw E f).coeff =
        (Finsupp.lsum ℂ (fun k => (Finsupp.lsingle k).comp (E k))) f.coeff := rfl
    rw [h1, Finsupp.lsum_apply]
    change (Finsupp.applyAddHom k)
      (f.coeff.sum fun b p => (Finsupp.lsingle (R := ℂ) (M := Polynomial ℂ) b) (E b p)) =
        E k (f.coeff k)
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Finsupp.lsingle_apply, hb]
    · intro hk
      rw [Finsupp.notMem_support_iff.mp hk]
      simp
  have hsingle : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (k : ℤ) (p : Polynomial ℂ),
      Draw E (AddMonoidAlgebra.single k p) = AddMonoidAlgebra.single k (E k p) := by
    intro E k p
    apply LaurentPolynomial.ext
    intro b
    rw [hcoeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  have hmul_raw : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ),
      (∀ (k l : ℤ) (p q : Polynomial ℂ), E (k + l) (p * q) = E k p * E l q) →
      ∀ x y : LaurentPolynomial (Polynomial ℂ),
        Draw E (x * y) = Draw E x * Draw E y := by
    intro E hpair
    have hss : ∀ (m : ℤ) (r : Polynomial ℂ) (n : ℤ) (s : Polynomial ℂ),
        Draw E (AddMonoidAlgebra.single m r * AddMonoidAlgebra.single n s) =
          Draw E (AddMonoidAlgebra.single m r) * Draw E (AddMonoidAlgebra.single n s) := by
      intro m r n s
      rw [AddMonoidAlgebra.single_mul_single, hsingle E, hpair]
      simp only [hsingle E, AddMonoidAlgebra.single_mul_single]
    have hsy : ∀ (m : ℤ) (r : Polynomial ℂ) (y : LaurentPolynomial (Polynomial ℂ)),
        Draw E (AddMonoidAlgebra.single m r * y) =
          Draw E (AddMonoidAlgebra.single m r) * Draw E y := by
      intro m r y
      induction y using AddMonoidAlgebra.induction with
      | zero => simp
      | single_add n s y hn hs ih =>
          rw [mul_add, map_add, ih, hss]
          simp only [map_add, mul_add]
    intro x y
    induction x using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add m r x hm hr ih =>
        rw [add_mul, map_add, ih, hsy]
        simp only [map_add, add_mul]
  let RefE : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ := fun _ =>
    (Polynomial.algEquivAevalNegX : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ).toLinearMap
  have href : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ),
      ((RefE k p).coeff j) = (-1 : ℂ) ^ j * p.coeff j := by
    intro k j p
    show ((Polynomial.algEquivAevalNegX p).coeff j) = (-1 : ℂ) ^ j * p.coeff j
    rw [Polynomial.algEquivAevalNegX_apply]
    induction p using Polynomial.induction_on generalizing j with
    | C a =>
        by_cases hj : j = 0
        · simp [hj]
        · simp [Polynomial.coeff_C, hj]
    | add p q ihp ihq => simp [ihp, ihq, mul_add]
    | monomial n a ih =>
        rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
            (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
          map_mul, Polynomial.aeval_X]
        cases j with
        | zero => simp
        | succ m =>
            rw [show (Polynomial.aeval (-Polynomial.X : Polynomial ℂ)
                  (Polynomial.C a * Polynomial.X ^ n)) * (-Polynomial.X) =
                -((Polynomial.aeval (-Polynomial.X : Polynomial ℂ)
                  (Polynomial.C a * Polynomial.X ^ n)) * Polynomial.X) by ring,
              Polynomial.coeff_neg, Polynomial.coeff_mul_X, ih,
              Polynomial.coeff_mul_X]
            rw [pow_succ]
            ring
  have hpairRef : ∀ (k l : ℤ) (p q : Polynomial ℂ),
      RefE (k + l) (p * q) = RefE k p * RefE l q := by
    intro k l p q
    show Polynomial.algEquivAevalNegX (p * q) =
      Polynomial.algEquivAevalNegX p * Polynomial.algEquivAevalNegX q
    exact map_mul _ _ _
  have hRefGL : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ),
      ((RefE k p).coeff j) ≠ 0 → p.coeff j ≠ 0 := by
    intro k j p hne h0
    exact hne (by rw [href k j p, h0, mul_zero])
  -- Draw preserves GL and IL for both multipliers (generic in E).
  have hGL : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ),
        ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ) (f : LaurentPolynomial (Polynomial ℂ)), f ∈ GL w → Draw E f ∈ GL w := by
    intro E hE w f hf k j hne
    rw [hcoeff] at hne
    exact hf k j (hE k j _ hne)
  have hIL : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (n : ℕ)
      (f : LaurentPolynomial (Polynomial ℂ)), f ∈ IL n → Draw E f ∈ IL n := by
    intro E n f hf k hk
    rw [hcoeff, hf k hk, map_zero]
  -- Descend to the quotient towers.
  letI : ∀ w : ℤ, AddCommGroup (GL w) := fun w => (GL w).addCommGroup
  let hfr : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ), GL w →ₗ[ℂ] GL w := fun E hE w => (Draw E).restrict (hGL E hE w)
  have hf_lim : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ) (n : ℕ), KL w n ≤ (KL w n).comap (hfr E hE w) := by
    intro E hE w n x hx
    exact hIL E n x.1 hx
  have hf_lim' : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ) (n : ℕ),
      ∃ m, KL w m ≤ (KL w n).comap (hfr E hE w) :=
    fun E hE w n => ⟨n, hf_lim E hE w n⟩
  let L : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ), ↥((TauCeti.ModuleTower.quotients (KL w) (hKL w)).lim) →ₗ[ℂ]
        ↥((TauCeti.ModuleTower.quotients (KL w) (hKL w)).lim) := fun E hE w =>
    TauCeti.ModuleTower.limQuotientsMap (hKL w) (hKL w)
      (hfr E hE w)
      (hf_lim' E hE w)
  have hLspec : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ) (n : ℕ) (x : ↥((TauCeti.ModuleTower.quotients (KL w) (hKL w)).lim))
      (a : GL w),
      TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n a =
          (TauCeti.ModuleTower.quotients (KL w) (hKL w)).limπ n x →
      (TauCeti.ModuleTower.quotients (KL w) (hKL w)).limπ n (L E hE w x) =
        TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n
          (hfr E hE w a) := by
    intro E hE w n x a ha
    exact TauCeti.ModuleTower.limπ_limQuotientsMap (hKL w) (hKL w) _ _
      (hf_lim E hE w n) ha
  -- Transport to the homogeneous pieces of K0 and assemble over the internal grading.
  let G := laur.2.2.2.1
  let Ew : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ), ↥(G w) →ₗ[ℂ] ↥(G w) := fun E hE w =>
    (p.degreeEquiv w).toLinearMap.comp ((L E hE w).comp (p.degreeEquiv w).symm.toLinearMap)
  let e : (⨁ w : ℤ, ↥(G w)) ≃ₗ[ℂ] laur.1 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G) p.isInternal
  have he_of : ∀ (w : ℤ) (x : ↥(G w)), e (DirectSum.of _ w x) = (x : laur.1) := by
    intro w x
    show DirectSum.coeLinearMap G (DirectSum.of _ w x) = (x : laur.1)
    simp
  let mkE : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0),
      laur.1 →ₗ[ℂ] laur.1 := fun E hE =>
    e.toLinearMap.comp ((DirectSum.lmap (fun w => Ew E hE w)).comp e.symm.toLinearMap)
  have hmkE_homog : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (w : ℤ) (x : ↥(G w)), mkE E hE (x : laur.1) = ((Ew E hE w x : ↥(G w)) : laur.1) := by
    intro E hE w x
    have h1 : e.symm (x : laur.1) = DirectSum.of _ w x := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_of]
    show e.toLinearMap ((DirectSum.lmap (fun w => Ew E hE w)) (e.symm (x : laur.1))) = _
    rw [h1, DirectSum.lmap_of]
    exact he_of w (Ew E hE w x)
  have hcoeff_Ew : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (μ : ℤ → ℕ → ℂ)
      (hμ : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) = μ k j * p.coeff j)
      (w : ℤ) (x : ↥(G w)) (j : ℕ) (k : ℤ),
      p.coefficient j k ((Ew E hE w x : ↥(G w)) : laur.1) =
        μ k j * p.coefficient j k (x : laur.1) := by
    intro E hE μ hμ w x j k
    by_cases hw : w = (j : ℤ) * 2 + k * degA
    · subst hw
      let xO : ↥((TauCeti.ModuleTower.quotients (KL _) (hKL _)).lim) :=
        (p.degreeEquiv _).symm x
      obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL _) (hKL _) (k.toNat + 1)
        ((TauCeti.ModuleTower.quotients (KL _) (hKL _)).limπ (k.toNat + 1) xO)
      have hcoeffx : p.coefficient j k (x : laur.1) = ((a.1.coeff k).coeff j) := by
        have h := p.coefficient_eq j k ((p.degreeEquiv _).symm x) a (by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact ha.symm)
        rwa [LinearEquiv.apply_symm_apply] at h
      have hlim := hLspec E hE _ (k.toNat + 1) xO a ha
      have hcoeffE : p.coefficient j k ((Ew E hE _ x : ↥(G _)) : laur.1) =
          ((Draw E a.1).coeff k).coeff j := by
        have h := p.coefficient_eq j k (L E hE _ xO) ((Draw E).restrict (hGL E hE _) a) (by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact hlim)
        have hEw : (p.degreeEquiv _ (L E hE _ xO) : laur.1) =
            ((Ew E hE _ x : ↥(G _)) : laur.1) := rfl
        rw [hEw] at h
        exact h
      rw [hcoeffE, hcoeffx, hcoeff, hμ]
    · have hz1 : p.coefficient j k ((Ew E hE w x : ↥(G w)) : laur.1) = 0 := by
        have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm (Ew E hE w x)) hw
        rwa [LinearEquiv.apply_symm_apply] at h
      have hz2 : p.coefficient j k (x : laur.1) = 0 := by
        have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm x) hw
        rwa [LinearEquiv.apply_symm_apply] at h
      rw [hz1, hz2, mul_zero]
  have hcomp : ∀ (j : ℕ) (k : ℤ) (g : laur.1),
      p.coefficient j k g =
        p.coefficient j k (((e.symm g) ((j : ℤ) * 2 + k * degA) :
          ↥(G ((j : ℤ) * 2 + k * degA))) : laur.1) := by
    intro j k g
    set w0 := (j : ℤ) * 2 + k * degA with hw0
    let c := e.symm g
    have hg : g = ∑ w ∈ c.support, ((c w : ↥(G w)) : laur.1) := by
      have h1 : g = e c := (LinearEquiv.apply_symm_apply e g).symm
      conv_lhs => rw [h1, ← DirectSum.sum_support_of c, map_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact he_of w (c w)
    conv_lhs => rw [hg, map_sum]
    rw [Finset.sum_eq_single w0]
    · intro w _ hw
      have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm (c w)) hw
      rwa [LinearEquiv.apply_symm_apply] at h
    · intro hw0not
      have hc0 : c w0 = 0 := DFinsupp.notMem_support_iff.mp hw0not
      simp [hc0]
  have hcoeffK : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (μ : ℤ → ℕ → ℂ)
      (hμ : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) = μ k j * p.coeff j)
      (j : ℕ) (k : ℤ) (f : laur.1),
      p.coefficient j k (mkE E hE f) = μ k j * p.coefficient j k f := by
    intro E hE μ hμ j k f
    have hcomp_mk : (e.symm (mkE E hE f)) ((j : ℤ) * 2 + k * degA) =
        Ew E hE _ ((e.symm f) ((j : ℤ) * 2 + k * degA)) := by
      have h1 : e.symm (mkE E hE f) =
          DirectSum.lmap (fun w => Ew E hE w) (e.symm f) := by
        show e.symm (e.toLinearMap
          ((DirectSum.lmap (fun w => Ew E hE w)) (e.symm.toLinearMap f))) = _
        simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [h1]
      simp [DirectSum.lmap_apply]
    rw [hcomp j k (mkE E hE f), hcomp_mk, hcoeff_Ew E hE μ hμ, ← hcomp j k f]
  have hGL_mul : ∀ {u v : ℤ} {f g : LaurentPolynomial (Polynomial ℂ)},
      f ∈ GL u → g ∈ GL v → f * g ∈ GL (u + v) := by
    intro u v f g hf hg k j hne
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
    change (Polynomial.lcoeff ℂ j) (∑ m₁ ∈ f.coeff.support,
      g.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then f.coeff m₁ * r₂ else 0) ≠ 0 at hne
    rw [map_sum] at hne
    obtain ⟨k1, hk1, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.sum, map_sum] at hne1
    obtain ⟨k2, hk2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    change (if k1 + k2 = k then f.coeff k1 * g.coeff k2 else 0).coeff j ≠ 0 at hne2
    split_ifs at hne2 with hk12
    · rw [Polynomial.coeff_mul] at hne2
      obtain ⟨⟨j1, j2⟩, hj12, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
      have hj1 : (f.coeff k1).coeff j1 ≠ 0 := left_ne_zero_of_mul hne3
      have hj2 : (g.coeff k2).coeff j2 ≠ 0 := right_ne_zero_of_mul hne3
      have hd1 := hf k1 j1 hj1
      have hd2 := hg k2 j2 hj2
      have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hj12
      rw [← hk12, ← hj_eq]
      push_cast
      linarith
    · exact absurd rfl hne2
  have hbound : ∀ (f : LaurentPolynomial (Polynomial ℂ)),
      ∃ m : ℕ, ∀ k : ℤ, k < -(m : ℤ) → f.coeff k = 0 := by
    intro f
    refine ⟨∑ k ∈ f.coeff.support, k.natAbs, fun k hk => ?_⟩
    by_contra hne
    have hkmem : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : k.natAbs ≤ ∑ k' ∈ f.coeff.support, k'.natAbs :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hkmem
    have hnn : (0 : ℤ) ≤ ((∑ k' ∈ f.coeff.support, k'.natAbs : ℕ) : ℤ) :=
      Nat.cast_nonneg _
    have hcast : (k.natAbs : ℤ) ≤ ((∑ k' ∈ f.coeff.support, k'.natAbs : ℕ) : ℤ) := by
      exact_mod_cast hle
    have hkneg : k < 0 := by omega
    have hnat : (k.natAbs : ℤ) = -k := by omega
    omega
  have key_homog : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (μ : ℤ → ℕ → ℂ)
      (hμ : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) = μ k j * p.coeff j)
      (hpair : ∀ (k l : ℤ) (p q : Polynomial ℂ), E (k + l) (p * q) = E k p * E l q)
      (u : ℤ) (a : ↥(G u)) (v : ℤ) (b : ↥(G v)),
      mkE E hE ((a : laur.1) * (b : laur.1)) =
        mkE E hE (a : laur.1) * mkE E hE (b : laur.1) := by
    intro E hE μ hμ hpair u a v b
    have hprod_mem : (a : laur.1) * (b : laur.1) ∈ G (u + v) := p.mul_mem u v a b
    have hEa_mem : mkE E hE (a : laur.1) ∈ G u := by
      rw [hmkE_homog E hE u a]; exact (Ew E hE u a).2
    have hEb_mem : mkE E hE (b : laur.1) ∈ G v := by
      rw [hmkE_homog E hE v b]; exact (Ew E hE v b).2
    have hmkEprod_mem : mkE E hE ((a : laur.1) * (b : laur.1)) ∈ G (u + v) := by
      rw [hmkE_homog E hE (u + v) ⟨(a : laur.1) * (b : laur.1), hprod_mem⟩]
      exact (Ew E hE (u + v) _).2
    apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub]
    by_cases hw : (j : ℤ) * 2 + k * degA = u + v
    · -- representatives at the needed precisions
      let cx : ↥((TauCeti.ModuleTower.quotients (KL u) (hKL u)).lim) :=
        (p.degreeEquiv u).symm a
      let cy : ↥((TauCeti.ModuleTower.quotients (KL v) (hKL v)).lim) :=
        (p.degreeEquiv v).symm b
      obtain ⟨a1, ha1⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL u) (hKL u)
        (k.toNat + 1)
        ((TauCeti.ModuleTower.quotients (KL u) (hKL u)).limπ (k.toNat + 1) cx)
      obtain ⟨b1, hb1⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL v) (hKL v)
        (k.toNat + 1)
        ((TauCeti.ModuleTower.quotients (KL v) (hKL v)).limπ (k.toNat + 1) cy)
      obtain ⟨m1, hm1⟩ := hbound a1.1
      obtain ⟨m2, hm2⟩ := hbound b1.1
      obtain ⟨a2, ha2⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL u) (hKL u)
        ((k.toNat + 1) + m2)
        ((TauCeti.ModuleTower.quotients (KL u) (hKL u)).limπ ((k.toNat + 1) + m2) cx)
      obtain ⟨b2, hb2⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL v) (hKL v)
        ((k.toNat + 1) + m1)
        ((TauCeti.ModuleTower.quotients (KL v) (hKL v)).limπ ((k.toNat + 1) + m1) cy)
      have ha2n : TauCeti.ModuleTower.quotientsπ (KL u) (hKL u) (k.toNat + 1) a2 =
          (TauCeti.ModuleTower.quotients (KL u) (hKL u)).limπ (k.toNat + 1) cx :=
        TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.le_add_right _ _) ha2
      have hb2n : TauCeti.ModuleTower.quotientsπ (KL v) (hKL v) (k.toNat + 1) b2 =
          (TauCeti.ModuleTower.quotients (KL v) (hKL v)).limπ (k.toNat + 1) cy :=
        TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.le_add_right _ _) hb2
      have hbound_a2 : ∀ k' : ℤ, k' < -(m1 : ℤ) → a2.1.coeff k' = 0 := by
        intro k' hk'
        have hk'n : k' < ((k.toNat + 1 : ℕ) : ℤ) := by
          have hnn : (0 : ℤ) ≤ ((k.toNat + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
          have hm1nn : (0 : ℤ) ≤ (m1 : ℤ) := Nat.cast_nonneg _
          omega
        have hker : TauCeti.ModuleTower.quotientsπ (KL u) (hKL u) (k.toNat + 1)
            (a2 - a1) = 0 := by
          rw [map_sub, ha2n, ha1, sub_self]
        have hmem : a2 - a1 ∈ KL u (k.toNat + 1) := by
          have h := LinearMap.mem_ker.mpr hker
          rwa [TauCeti.ModuleTower.ker_quotientsπ] at h
        have hdiff : ((a2 - a1 : GL u).1.coeff k') = 0 := hmem k' hk'n
        simp only [Submodule.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
        rw [hm1 k' hk'] at hdiff
        simpa using hdiff
      have hbound_b2 : ∀ k' : ℤ, k' < -(m2 : ℤ) → b2.1.coeff k' = 0 := by
        intro k' hk'
        have hk'n : k' < ((k.toNat + 1 : ℕ) : ℤ) := by
          have hnn : (0 : ℤ) ≤ ((k.toNat + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
          have hm2nn : (0 : ℤ) ≤ (m2 : ℤ) := Nat.cast_nonneg _
          omega
        have hker : TauCeti.ModuleTower.quotientsπ (KL v) (hKL v) (k.toNat + 1)
            (b2 - b1) = 0 := by
          rw [map_sub, hb2n, hb1, sub_self]
        have hmem : b2 - b1 ∈ KL v (k.toNat + 1) := by
          have h := LinearMap.mem_ker.mpr hker
          rwa [TauCeti.ModuleTower.ker_quotientsπ] at h
        have hdiff : ((b2 - b1 : GL v).1.coeff k') = 0 := hmem k' hk'n
        simp only [Submodule.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
        rw [hm2 k' hk'] at hdiff
        simpa using hdiff
      have hab : a2.1 * b2.1 ∈ GL (u + v) := hGL_mul a2.2 b2.2
      have hrep_a2 : cx.1 ((k.toNat + 1) + m2) =
          TauCeti.ModuleTower.quotientsπ (KL u) (hKL u) ((k.toNat + 1) + m2) a2 := by
        rw [← TauCeti.ModuleTower.limπ_apply]; exact ha2.symm
      have hrep_b2 : cy.1 ((k.toNat + 1) + m1) =
          TauCeti.ModuleTower.quotientsπ (KL v) (hKL v) ((k.toNat + 1) + m1) b2 := by
        rw [← TauCeti.ModuleTower.limπ_apply]; exact hb2.symm
      have hcx : (p.degreeEquiv u cx : laur.1) = (a : laur.1) :=
        congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)
      have hcy : (p.degreeEquiv v cy : laur.1) = (b : laur.1) :=
        congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)
      have hcoeff_prod : ∀ (u' : ℤ)
          (x : ↥((TauCeti.ModuleTower.quotients (KL u') (hKL u')).lim))
          (v' : ℤ) (y : ↥((TauCeti.ModuleTower.quotients (KL v') (hKL v')).lim))
          (m1' m2' : ℕ) (a2' : GL u') (b2' : GL v')
          (hab' : a2'.1 * b2'.1 ∈ GL (u' + v'))
          (hxy' : (p.degreeEquiv u' x : laur.1) * (p.degreeEquiv v' y : laur.1) ∈ G (u' + v'))
          (hw' : (j : ℤ) * 2 + k * degA = u' + v')
          (hb1' : ∀ k' : ℤ, k' < -(m1' : ℤ) → a2'.1.coeff k' = 0)
          (hb2' : ∀ k' : ℤ, k' < -(m2' : ℤ) → b2'.1.coeff k' = 0)
          (hr1' : x.1 ((k.toNat + 1) + m2') =
            TauCeti.ModuleTower.quotientsπ (KL u') (hKL u') ((k.toNat + 1) + m2') a2')
          (hr2' : y.1 ((k.toNat + 1) + m1') =
            TauCeti.ModuleTower.quotientsπ (KL v') (hKL v') ((k.toNat + 1) + m1') b2'),
          p.coefficient j k ((p.degreeEquiv u' x : laur.1) * (p.degreeEquiv v' y : laur.1)) =
            (((a2'.1 * b2'.1).coeff k).coeff j) := by
        intro u' x v' y m1' m2' a2' b2' hab' hxy' hw' hb1' hb2' hr1' hr2'
        have htrunc := p.product_truncation u' v' x y (k.toNat + 1) m1' m2' a2' b2'
          hab' hxy' hb1' hb2' hr1' hr2'
        have key : ∀ (s : ℤ) (hs : s = u' + v')
            (hp : (p.degreeEquiv u' x : laur.1) * (p.degreeEquiv v' y : laur.1) ∈ G s)
            (hq : a2'.1 * b2'.1 ∈ GL s),
            ((p.degreeEquiv s).symm ⟨(p.degreeEquiv u' x : laur.1) *
              (p.degreeEquiv v' y : laur.1), hp⟩).1 (k.toNat + 1) =
              TauCeti.ModuleTower.quotientsπ (KL s) (hKL s) (k.toNat + 1)
                ⟨a2'.1 * b2'.1, hq⟩ := by
          intro s hs hp hq
          subst hs
          exact htrunc
        have htrunc_s := key _ hw' (hw'.symm ▸ hxy') (hw'.symm ▸ hab')
        have h := p.coefficient_eq j k
          ((p.degreeEquiv _).symm ⟨(p.degreeEquiv u' x : laur.1) *
            (p.degreeEquiv v' y : laur.1), hw'.symm ▸ hxy'⟩)
            ⟨a2'.1 * b2'.1, hw'.symm ▸ hab'⟩ htrunc_s
        rwa [LinearEquiv.apply_symm_apply] at h
      have hxy : (p.degreeEquiv u cx : laur.1) * (p.degreeEquiv v cy : laur.1) ∈
          G (u + v) := by
        rw [hcx, hcy]; exact hprod_mem
      have hcoeff_ab := hcoeff_prod u cx v cy m1 m2 a2 b2 hab hxy hw
        hbound_a2 hbound_b2 hrep_a2 hrep_b2
      rw [hcx, hcy] at hcoeff_ab
      have hrep_Ea : (L E hE u cx).1 ((k.toNat + 1) + m2) =
          TauCeti.ModuleTower.quotientsπ (KL u) (hKL u) ((k.toNat + 1) + m2)
            (hfr E hE u a2) := by
        rw [← TauCeti.ModuleTower.limπ_apply]
        exact hLspec E hE u ((k.toNat + 1) + m2) cx a2 ha2
      have hbound_Ea : ∀ k' : ℤ, k' < -(m1 : ℤ) →
          (hfr E hE u a2).1.coeff k' = 0 := by
        intro k' hk'
        show (Draw E a2.1).coeff k' = 0
        rw [hcoeff, hbound_a2 k' hk', map_zero]
      have hrep_Eb : (L E hE v cy).1 ((k.toNat + 1) + m1) =
          TauCeti.ModuleTower.quotientsπ (KL v) (hKL v) ((k.toNat + 1) + m1)
            (hfr E hE v b2) := by
        rw [← TauCeti.ModuleTower.limπ_apply]
        exact hLspec E hE v ((k.toNat + 1) + m1) cy b2 hb2
      have hbound_Eb : ∀ k' : ℤ, k' < -(m2 : ℤ) →
          (hfr E hE v b2).1.coeff k' = 0 := by
        intro k' hk'
        show (Draw E b2.1).coeff k' = 0
        rw [hcoeff, hbound_b2 k' hk', map_zero]
      have hab_EaEb : (hfr E hE u a2).1 * (hfr E hE v b2).1 ∈ GL (u + v) :=
        hGL_mul (hfr E hE u a2).2 (hfr E hE v b2).2
      have hEcx : (p.degreeEquiv u (L E hE u cx) : laur.1) = mkE E hE (a : laur.1) := by
        rw [hmkE_homog E hE u a]
        rfl
      have hEcy : (p.degreeEquiv v (L E hE v cy) : laur.1) = mkE E hE (b : laur.1) := by
        rw [hmkE_homog E hE v b]
        rfl
      have hxy_EaEb : (p.degreeEquiv u (L E hE u cx) : laur.1) *
          (p.degreeEquiv v (L E hE v cy) : laur.1) ∈ G (u + v) := by
        rw [hEcx, hEcy]
        exact p.mul_mem u v ⟨mkE E hE (a : laur.1), hEa_mem⟩ ⟨mkE E hE (b : laur.1), hEb_mem⟩
      have hcoeff_EaEb := hcoeff_prod u (L E hE u cx) v (L E hE v cy) m1 m2
        (hfr E hE u a2) (hfr E hE v b2) hab_EaEb hxy_EaEb hw
        hbound_Ea hbound_Eb hrep_Ea hrep_Eb
      rw [hEcx, hEcy] at hcoeff_EaEb
      have hcoeff_mkEab : p.coefficient j k (mkE E hE ((a : laur.1) * (b : laur.1))) =
          (((Draw E (a2.1 * b2.1)).coeff k).coeff j) := by
        rw [hcoeffK E hE μ hμ j k ((a : laur.1) * (b : laur.1)), hcoeff_ab,
          ← hμ k j ((a2.1 * b2.1).coeff k), ← hcoeff]
      have hraw : ((Draw E (a2.1 * b2.1)).coeff k).coeff j =
          (((Draw E a2.1 * Draw E b2.1).coeff k).coeff j) := by
        rw [hmul_raw E hpair a2.1 b2.1]
      rw [hcoeff_mkEab, hcoeff_EaEb, hraw]
      exact sub_self _
    · have hz : ∀ (y : laur.1), y ∈ G (u + v) → p.coefficient j k y = 0 := by
        intro y hy
        have h := p.coefficient_eq_zero j k (u + v)
          ((p.degreeEquiv (u + v)).symm ⟨y, hy⟩) (Ne.symm hw)
        rwa [LinearEquiv.apply_symm_apply] at h
      rw [hz _ hmkEprod_mem,
        hz _ (p.mul_mem u v ⟨mkE E hE (a : laur.1), hEa_mem⟩ ⟨mkE E hE (b : laur.1), hEb_mem⟩)]
      simp
  have hmulK : ∀ (E : ℤ → Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
      (hE : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) ≠ 0 → p.coeff j ≠ 0)
      (μ : ℤ → ℕ → ℂ)
      (hμ : ∀ (k : ℤ) (j : ℕ) (p : Polynomial ℂ), ((E k p).coeff j) = μ k j * p.coeff j)
      (hpair : ∀ (k l : ℤ) (p q : Polynomial ℂ), E (k + l) (p * q) = E k p * E l q)
      (f g : laur.1),
      mkE E hE (f * g) = mkE E hE f * mkE E hE g := by
    intro E hE μ hμ hpair
    have key1 : ∀ (c : ⨁ w : ℤ, ↥(G w)) (g : laur.1),
        mkE E hE ((e c) * g) = mkE E hE (e c) * mkE E hE g := by
      intro c
      induction c using DirectSum.induction_on with
      | zero => intro g; simp
      | of w a =>
          intro g
          have key2 : ∀ (d : ⨁ w : ℤ, ↥(G w)),
              mkE E hE ((a : laur.1) * (e d)) =
                mkE E hE (a : laur.1) * mkE E hE (e d) := by
            intro d
            induction d using DirectSum.induction_on with
            | zero => simp
            | of v b =>
                rw [he_of v b]
                exact key_homog E hE μ hμ hpair w a v b
            | add d1 d2 ih1 ih2 =>
                simp only [map_add, mul_add, ih1, ih2]
          have hg : g = e (e.symm g) := (LinearEquiv.apply_symm_apply e g).symm
          rw [hg, he_of w a]
          exact key2 (e.symm g)
      | add c1 c2 ih1 ih2 =>
          intro g
          simp only [map_add, add_mul, ih1, ih2]
    intro f g
    have h := key1 (e.symm f) g
    rwa [LinearEquiv.apply_symm_apply] at h
  have hcoeffRef : ∀ (j : ℕ) (k : ℤ) (f : laur.1),
      p.coefficient j k (mkE RefE hRefGL f) =
        (-1 : ℂ) ^ j * p.coefficient j k f :=
    fun j k f => hcoeffK RefE hRefGL (fun _ j => (-1 : ℂ) ^ j) href j k f
  have hform1 : ∀ (j : ℕ) (k : ℤ),
      (((1 : LaurentPolynomial (Polynomial ℂ)).coeff k).coeff j) =
        if j = 0 ∧ k = 0 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      simp [hj, hk, LaurentPolynomial.coeff_one, Polynomial.coeff_one]
  have hformCz : ∀ (j : ℕ) (k : ℤ),
      (((LaurentPolynomial.C Polynomial.X).coeff k).coeff j) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 1 <;> by_cases hk : k = 0 <;>
      simp [hj, hk, Polynomial.coeff_X, eq_comm]
  have hformTa : ∀ (j : ℕ) (k : ℤ),
      ((((LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 0 <;> by_cases hk : k = 1 <;>
      simp [hj, hk, Polynomial.coeff_one, eq_comm]
  have hf1 : ∀ (k : ℤ) (j : ℕ),
      (((1 : LaurentPolynomial (Polynomial ℂ)).coeff k).coeff j) ≠ 0 →
        (j : ℤ) * 2 + k * degA = 0 := by
    intro k j hne
    rw [hform1 j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · exact absurd rfl hne
  have hfCz : ∀ (k : ℤ) (j : ℕ),
      (((LaurentPolynomial.C (Polynomial.X : Polynomial ℂ)).coeff k).coeff j) ≠ 0 →
        (j : ℤ) * 2 + k * degA = 2 := by
    intro k j hne
    rw [hformCz j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · exact absurd rfl hne
  have hfTa : ∀ (k : ℤ) (j : ℕ),
      ((((LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j) ≠ 0 →
        (j : ℤ) * 2 + k * degA = degA := by
    intro k j hne
    rw [hformTa j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · exact absurd rfl hne
  have h1coeff : ∀ (j : ℕ) (k : ℤ), p.coefficient j k (1 : laur.1) =
      if j = 0 ∧ k = 0 then (1 : ℂ) else 0 := by
    intro j k
    have h := p.coefficient_polynomialMap_of_homogeneous 0 1 hf1 j k
    rw [map_one] at h
    rw [h, hform1 j k]
  have honeK : mkE RefE hRefGL 1 = 1 := by
    apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hcoeffRef j k 1, h1coeff j k]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp
  let reflectAlg : laur.1 →ₐ[ℂ] laur.1 :=
    AlgHom.ofLinearMap (mkE RefE hRefGL) honeK
      (fun f g => hmulK RefE hRefGL (fun _ j => (-1 : ℂ) ^ j) href hpairRef f g)
  refine ⟨reflectAlg, ?_, ?_, ?_, ?_⟩
  · intro w x hx
    rw [AlgHom.ofLinearMap_apply]
    show mkE RefE hRefGL x ∈ laur.2.2.2.1 w
    show mkE RefE hRefGL ((⟨x, hx⟩ : ↥(G w)) : laur.1) ∈ G w
    rw [hmkE_homog RefE hRefGL w ⟨x, hx⟩]
    exact (Ew RefE hRefGL w ⟨x, hx⟩).2
  · intro j k f
    rw [AlgHom.ofLinearMap_apply]
    exact hcoeffRef j k f
  · -- reflection negates z
    have hzcoeff : ∀ (j : ℕ) (k : ℤ),
        p.coefficient j k (p.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
          if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
      intro j k
      rw [p.coefficient_polynomialMap_of_homogeneous 2 _ hfCz j k, hformCz j k]
    show reflectAlg (p.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
      -(p.polynomialMap (LaurentPolynomial.C Polynomial.X))
    rw [AlgHom.ofLinearMap_apply]
    apply eq_neg_of_add_eq_zero_left
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_add, hcoeffRef j k, hzcoeff j k]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp
  · -- reflection fixes a
    have hacoeff : ∀ (j : ℕ) (k : ℤ),
        p.coefficient j k (p.polynomialMap
          (LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))) =
          if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
      intro j k
      rw [p.coefficient_polynomialMap_of_homogeneous degA _ hfTa j k, hformTa j k]
    show reflectAlg (p.polynomialMap
        (LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))) =
      p.polynomialMap (LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))
    rw [AlgHom.ofLinearMap_apply]
    apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hcoeffRef j k, hacoeff j k]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp

end HodgeAtoms
