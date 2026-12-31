module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Descending a filtration-preserving linear map on the homogeneous Laurent pieces to
compatible quotient sequences gives degree-wise linear maps on the graded pieces of a
Laurent completion presentation, with the stated coordinate formula. Here `GLw`, `IL`,
`KL` are the homogeneous pieces, filtration, and induced filtration for `deg z = 2`,
exactly as in the presentation. -/
theorem scalarEval_phiGL_exists (R : Type) [CommRing R] (degA : ℤ)
    {K0 : Type} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}
    (p : LaurentCompletionPresentation R 2 degA K0 G) (hdegA : degA = -1 ∨ degA = -2) :
    let GLw : ℤ → Submodule R (LaurentPolynomial (Polynomial R)) := fun w =>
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
          exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) };
    let IL : ℕ → Submodule R (LaurentPolynomial (Polynomial R)) := fun n =>
      { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
        add_mem' := fun {f g} hf hg k hk => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
        zero_mem' := fun k _ => by simp
        smul_mem' := fun r {f} hf k hk => by
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] };
    let KL : ∀ w : ℤ, ℕ → Submodule R (GLw w) := fun w n => (IL n).comap (GLw w).subtype;
    let hKL : ∀ w : ℤ, Antitone (KL w) := (by
      intro w a b hnm
      apply Submodule.comap_mono
      intro x hx k hk
      exact hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm)));
    ∀ (ψGL : ∀ w : ℤ, GLw w →ₗ[R] GLw w),
      (∀ (w : ℤ) (n : ℕ), KL w n ≤ Submodule.comap (ψGL w) (KL w n)) →
      (∀ (w : ℤ) (f : GLw w), ((ψGL w f) : LaurentPolynomial (Polynomial R)) =
        (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R)))
          (f : LaurentPolynomial (Polynomial R))) →
      ∃ φdeg : ∀ w : ℤ, G w →ₗ[R] G w,
        (∀ (w : ℤ) (x : G w) (n : ℕ) (b : GLw w),
          (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) b =
            ((LaurentCompletionPresentation.degreeEquiv p w).symm x).1 n →
          ((LaurentCompletionPresentation.degreeEquiv p w).symm (φdeg w x)).1 n =
            (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) (ψGL w b)) ∧
        (∀ (u v : ℤ) (x : G u) (y : G v),
          φdeg (u + v) ⟨(x : K0) * (y : K0), LaurentCompletionPresentation.mul_mem p u v x y⟩ =
            ⟨((φdeg u x) : K0) * ((φdeg v y) : K0),
              LaurentCompletionPresentation.mul_mem p u v (φdeg u x) (φdeg v y)⟩) := by
  intro GLw IL KL hKL ψGL hfilt hψcoe
  classical
  have hGLmem : ∀ (w : ℤ) (f : LaurentPolynomial (Polynomial R)),
      f ∈ GLw w ↔ ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = w := fun w f => Iff.rfl
  have hΨ : ∀ (f : LaurentPolynomial (Polynomial R)) (k : ℤ),
      ((AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R))) f).coeff k =
        (Polynomial.aeval (0 : Polynomial R)) (f.coeff k) :=
    fun f k => AddMonoidAlgebra.coeff_mapAlgHom _ f k
  have hGLmul : ∀ {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GLw u → y ∈ GLw v → x * y ∈ GLw (u + v) := by
    intro u v x y hx hy
    rw [hGLmem] at hx hy
    rw [hGLmem]
    intro k j hne
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
    change (Polynomial.lcoeff R j) (∑ m₁ ∈ x.coeff.support,
      y.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then x.coeff m₁ * r₂ else 0) ≠ 0 at hne
    rw [map_sum] at hne
    obtain ⟨k1, hk1, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.sum, map_sum] at hne1
    obtain ⟨k2, hk2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    change (if k1 + k2 = k then x.coeff k1 * y.coeff k2 else 0).coeff j ≠ 0 at hne2
    split_ifs at hne2 with hk12
    · rw [Polynomial.coeff_mul] at hne2
      obtain ⟨⟨j1, j2⟩, hj12, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
      have hj1 : (x.coeff k1).coeff j1 ≠ 0 := left_ne_zero_of_mul hne3
      have hj2 : (y.coeff k2).coeff j2 ≠ 0 := right_ne_zero_of_mul hne3
      have hd1 := hx k1 j1 hj1
      have hd2 := hy k2 j2 hj2
      have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hj12
      rw [← hk12, ← hj_eq]
      push_cast
      linarith
    · exact absurd rfl hne2
  have hlow : ∀ (w : ℤ) (f : GLw w) (k : ℤ), k < -(w.toNat : ℤ) →
      ((f : GLw w) : LaurentPolynomial (Polynomial R)).coeff k = 0 := by
    intro w f k hk
    by_contra hne
    have hex : ∃ j : ℕ, (((f : GLw w) : LaurentPolynomial (Polynomial R)).coeff k).coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext j
      rw [Polynomial.coeff_zero]
      exact hall j
    obtain ⟨j, hj⟩ := hex
    have hdeg := (hGLmem w _).mp f.2 k j hj
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
    rcases hdegA with h | h <;> rw [h] at hdeg <;> omega
  let φdeg : ∀ w : ℤ, G w →ₗ[R] G w := fun w =>
    (LaurentCompletionPresentation.degreeEquiv p w).toLinearMap.comp
      ((TauCeti.ModuleTower.limQuotientsMap (hKL w) (hKL w) (ψGL w)
        (fun n => ⟨n, hfilt w n⟩)).comp
          (LaurentCompletionPresentation.degreeEquiv p w).symm.toLinearMap)
  have hseq : ∀ (w : ℤ) (x : G w) (n : ℕ) (b : GLw w),
      (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) b =
        ((LaurentCompletionPresentation.degreeEquiv p w).symm x).1 n →
      ((LaurentCompletionPresentation.degreeEquiv p w).symm (φdeg w x)).1 n =
        (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) (ψGL w b) := by
    intro w x n b hb
    show ((LaurentCompletionPresentation.degreeEquiv p w).symm
        (((LaurentCompletionPresentation.degreeEquiv p w).toLinearMap.comp
          ((TauCeti.ModuleTower.limQuotientsMap (hKL w) (hKL w) (ψGL w)
            (fun n => ⟨n, hfilt w n⟩)).comp
              (LaurentCompletionPresentation.degreeEquiv p w).symm.toLinearMap)) x)).1 n = _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rw [← TauCeti.ModuleTower.limπ_apply]
    exact TauCeti.ModuleTower.limπ_limQuotientsMap (R := R) (M := GLw w) (J := KL w)
      (S := R) (τ := RingHom.id R) (N := GLw w) (J' := KL w) (hKL w) (hKL w) (ψGL w)
      (fun n => ⟨n, hfilt w n⟩) (hfilt w n)
      (x := (LaurentCompletionPresentation.degreeEquiv p w).symm x) (b := b)
      (by rw [TauCeti.ModuleTower.limπ_apply]; exact hb)
  have hmul : ∀ (u v : ℤ) (x : G u) (y : G v),
      φdeg (u + v) ⟨(x : K0) * (y : K0), LaurentCompletionPresentation.mul_mem p u v x y⟩ =
        ⟨((φdeg u x) : K0) * ((φdeg v y) : K0),
          LaurentCompletionPresentation.mul_mem p u v (φdeg u x) (φdeg v y)⟩ := by
    intro u v x y
    apply EquivLike.injective (LaurentCompletionPresentation.degreeEquiv p (u + v)).symm
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (n + v.toNat)
      (((LaurentCompletionPresentation.degreeEquiv p u).symm x).1 (n + v.toNat))
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (n + u.toNat)
      (((LaurentCompletionPresentation.degreeEquiv p v).symm y).1 (n + u.toNat))
    have hab : (a : LaurentPolynomial (Polynomial R)) *
        (b : LaurentPolynomial (Polynomial R)) ∈ GLw (u + v) := hGLmul a.2 b.2
    have hxy1 : ((LaurentCompletionPresentation.degreeEquiv p u
          ((LaurentCompletionPresentation.degreeEquiv p u).symm x)) : K0) *
        ((LaurentCompletionPresentation.degreeEquiv p v
          ((LaurentCompletionPresentation.degreeEquiv p v).symm y)) : K0) ∈ G (u + v) := by
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact LaurentCompletionPresentation.mul_mem p u v x y
    have hP1 := LaurentCompletionPresentation.product_truncation p u v
      ((LaurentCompletionPresentation.degreeEquiv p u).symm x)
      ((LaurentCompletionPresentation.degreeEquiv p v).symm y)
      n u.toNat v.toNat a b hab hxy1
      (fun k hk => hlow u a k hk) (fun k hk => hlow v b k hk) ha.symm hb.symm
    have helem1 : (⟨((LaurentCompletionPresentation.degreeEquiv p u
          ((LaurentCompletionPresentation.degreeEquiv p u).symm x)) : K0) *
          ((LaurentCompletionPresentation.degreeEquiv p v
            ((LaurentCompletionPresentation.degreeEquiv p v).symm y)) : K0), hxy1⟩ : G (u + v)) =
        ⟨(x : K0) * (y : K0), LaurentCompletionPresentation.mul_mem p u v x y⟩ := by
      apply Subtype.ext
      simp
    have hrep1 : (TauCeti.ModuleTower.quotientsπ (KL (u + v)) (hKL (u + v)) n)
          (⟨(a : LaurentPolynomial (Polynomial R)) * (b : LaurentPolynomial (Polynomial R)), hab⟩ : GLw (u + v)) =
        ((LaurentCompletionPresentation.degreeEquiv p (u + v)).symm
          ⟨(x : K0) * (y : K0), LaurentCompletionPresentation.mul_mem p u v x y⟩).1 n := by
      rw [← helem1]
      exact hP1.symm
    have hab2 : ((ψGL u a) : LaurentPolynomial (Polynomial R)) *
        ((ψGL v b) : LaurentPolynomial (Polynomial R)) ∈ GLw (u + v) :=
      hGLmul (ψGL u a).2 (ψGL v b).2
    have hxy2 : ((LaurentCompletionPresentation.degreeEquiv p u
            ((LaurentCompletionPresentation.degreeEquiv p u).symm (φdeg u x))) : K0) *
        ((LaurentCompletionPresentation.degreeEquiv p v
          ((LaurentCompletionPresentation.degreeEquiv p v).symm (φdeg v y))) : K0) ∈ G (u + v) := by
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact LaurentCompletionPresentation.mul_mem p u v (φdeg u x) (φdeg v y)
    have hP2 := LaurentCompletionPresentation.product_truncation p u v
      ((LaurentCompletionPresentation.degreeEquiv p u).symm (φdeg u x))
      ((LaurentCompletionPresentation.degreeEquiv p v).symm (φdeg v y))
      n u.toNat v.toNat (ψGL u a) (ψGL v b) hab2 hxy2
      (fun k hk => by rw [hψcoe, hΨ, hlow u a k hk, map_zero])
      (fun k hk => by rw [hψcoe, hΨ, hlow v b k hk, map_zero])
      (hseq u x (n + v.toNat) a ha) (hseq v y (n + u.toNat) b hb)
    have helem2 : (⟨((LaurentCompletionPresentation.degreeEquiv p u
            ((LaurentCompletionPresentation.degreeEquiv p u).symm (φdeg u x))) : K0) *
          ((LaurentCompletionPresentation.degreeEquiv p v
            ((LaurentCompletionPresentation.degreeEquiv p v).symm (φdeg v y))) : K0), hxy2⟩ :
          G (u + v)) =
        ⟨((φdeg u x) : K0) * ((φdeg v y) : K0),
          LaurentCompletionPresentation.mul_mem p u v (φdeg u x) (φdeg v y)⟩ := by
      apply Subtype.ext
      simp
    calc ((LaurentCompletionPresentation.degreeEquiv p (u + v)).symm (φdeg (u + v)
            ⟨(x : K0) * (y : K0), LaurentCompletionPresentation.mul_mem p u v x y⟩)).1 n
        = (TauCeti.ModuleTower.quotientsπ (KL (u + v)) (hKL (u + v)) n)
            (ψGL (u + v) ⟨(a : LaurentPolynomial (Polynomial R)) *
              (b : LaurentPolynomial (Polynomial R)), hab⟩) :=
          hseq (u + v) _ n ⟨(a : LaurentPolynomial (Polynomial R)) *
            (b : LaurentPolynomial (Polynomial R)), hab⟩ hrep1
      _ = (TauCeti.ModuleTower.quotientsπ (KL (u + v)) (hKL (u + v)) n)
            (⟨((ψGL u a) : LaurentPolynomial (Polynomial R)) *
              ((ψGL v b) : LaurentPolynomial (Polynomial R)), hab2⟩ : GLw (u + v)) := by
          congr 1
          apply Subtype.ext
          show ((ψGL (u + v) ⟨(a : LaurentPolynomial (Polynomial R)) *
                (b : LaurentPolynomial (Polynomial R)), hab⟩) :
              LaurentPolynomial (Polynomial R)) =
            ((ψGL u a) : LaurentPolynomial (Polynomial R)) *
              ((ψGL v b) : LaurentPolynomial (Polynomial R))
          rw [hψcoe, hψcoe, hψcoe]
          exact map_mul _ _ _
      _ = ((LaurentCompletionPresentation.degreeEquiv p (u + v)).symm
            ⟨((φdeg u x) : K0) * ((φdeg v y) : K0),
              LaurentCompletionPresentation.mul_mem p u v (φdeg u x) (φdeg v y)⟩).1 n := by
          rw [← helem2]
          exact hP2.symm
  exact ⟨φdeg, hseq, hmul⟩

/-- The coefficient, unit, and scalar laws for the degree-wise maps obtained by
descending evaluation at `z = 0` in a Laurent completion presentation. Here `Ψ` is
coefficientwise evaluation at `z = 0` on Laurent polynomials via
`Polynomial.aeval (0 : Polynomial R)`. -/
theorem scalarEval_phiGL_properties (R : Type) [CommRing R] (degA : ℤ)
    {K0 : Type} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}
    (p : LaurentCompletionPresentation R 2 degA K0 G) :
    let GLw : ℤ → Submodule R (LaurentPolynomial (Polynomial R)) := fun w =>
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
          exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) };
    let IL : ℕ → Submodule R (LaurentPolynomial (Polynomial R)) := fun n =>
      { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
        add_mem' := fun {f g} hf hg k hk => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
        zero_mem' := fun k _ => by simp
        smul_mem' := fun r {f} hf k hk => by
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] };
    let KL : ∀ w : ℤ, ℕ → Submodule R (GLw w) := fun w n => (IL n).comap (GLw w).subtype;
    let hKL : ∀ w : ℤ, Antitone (KL w) := (by
      intro w a b hnm
      apply Submodule.comap_mono
      intro x hx k hk
      exact hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm)));
    ∀ (ψGL : ∀ w : ℤ, GLw w →ₗ[R] GLw w)
      (φdeg : ∀ w : ℤ, G w →ₗ[R] G w),
      (∀ (w : ℤ) (f : GLw w), ((ψGL w f) : LaurentPolynomial (Polynomial R)) =
        (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R)))
          (f : LaurentPolynomial (Polynomial R))) →
      (∀ (w : ℤ) (x : G w) (n : ℕ) (b : GLw w),
        (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) b =
          ((LaurentCompletionPresentation.degreeEquiv p w).symm x).1 n →
        ((LaurentCompletionPresentation.degreeEquiv p w).symm (φdeg w x)).1 n =
          (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) (ψGL w b)) →
      (∀ (w : ℤ) (y : G w) (j : ℕ) (t : ℤ),
        LaurentCompletionPresentation.coefficient p j t ((φdeg w y) : K0) =
          if j = 0 then LaurentCompletionPresentation.coefficient p 0 t (y : K0) else 0) ∧
      (φdeg 0 ⟨1, LaurentCompletionPresentation.one_mem p⟩ = ⟨1, LaurentCompletionPresentation.one_mem p⟩) ∧
      (∀ r0 : R, φdeg 0 ⟨algebraMap R K0 r0, LaurentCompletionPresentation.algebraMap_mem p r0⟩ =
        ⟨algebraMap R K0 r0, LaurentCompletionPresentation.algebraMap_mem p r0⟩) := by
  intro GLw IL KL hKL ψGL φdeg hψGLcoe hseq
  classical
  have hGLmem : ∀ (w : ℤ) (f : LaurentPolynomial (Polynomial R)),
      f ∈ GLw w ↔ ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = w := fun w f => Iff.rfl
  have hΨ : ∀ (f : LaurentPolynomial (Polynomial R)) (k : ℤ),
      ((AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R))) f).coeff k =
        (Polynomial.aeval (0 : Polynomial R)) (f.coeff k) :=
    fun f k => AddMonoidAlgebra.coeff_mapAlgHom _ f k
  have haeval0 : ∀ (q : Polynomial R) (j : ℕ),
      ((Polynomial.aeval (0 : Polynomial R)) q).coeff j =
        if j = 0 then q.coeff 0 else 0 := by
    intro q j
    have h : (Polynomial.aeval (0 : Polynomial R)) q = Polynomial.C (q.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero']
      simp
    rw [h]
    simp [Polynomial.coeff_C]
  have hGLone : (1 : LaurentPolynomial (Polynomial R)) ∈ GLw 0 := by
    rw [hGLmem]
    intro k j hne
    change ((AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)).coeff k).coeff j ≠ 0 at hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with hk
    · subst hk
      rw [Polynomial.coeff_one] at hne
      split_ifs at hne with hj
      · subst hj; simp
      · exact absurd rfl hne
    · simp at hne
  have hGLalg : ∀ r0 : R, algebraMap R (LaurentPolynomial (Polynomial R)) r0 ∈ GLw 0 := by
    intro r0
    have h1 : algebraMap R (LaurentPolynomial (Polynomial R)) r0 =
        LaurentPolynomial.C (Polynomial.C r0) := by
      ext k
      by_cases hk : k = 0
      · subst hk
        simp [LaurentPolynomial.C_apply]
      · simp [LaurentPolynomial.C_apply, hk]
    rw [hGLmem]
    intro k j hne
    rw [h1, LaurentPolynomial.C_apply] at hne
    split_ifs at hne with hk
    · subst hk
      rw [Polynomial.coeff_C] at hne
      split_ifs at hne with hj
      · subst hj; simp
      · exact absurd rfl hne
    · simp at hne
  refine ⟨?_, ?_, ?_⟩
  · -- coefficients on homogeneous elements
    intro w y j t
    by_cases hw : w = (j : ℤ) * 2 + t * degA
    · subst hw
      obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (t.toNat + 1)
        ((((LaurentCompletionPresentation.degreeEquiv p ((j : ℤ) * 2 + t * degA)).symm y)).1 (t.toNat + 1))
      have h1 := LaurentCompletionPresentation.coefficient_eq p j t ((LaurentCompletionPresentation.degreeEquiv p ((j : ℤ) * 2 + t * degA)).symm y) b hb.symm
      rw [LinearEquiv.apply_symm_apply] at h1
      have h2 := LaurentCompletionPresentation.coefficient_eq p j t ((LaurentCompletionPresentation.degreeEquiv p ((j : ℤ) * 2 + t * degA)).symm (φdeg ((j : ℤ) * 2 + t * degA) y)) (ψGL ((j : ℤ) * 2 + t * degA) b)
        (hseq ((j : ℤ) * 2 + t * degA) y (t.toNat + 1) b hb)
      rw [LinearEquiv.apply_symm_apply] at h2
      rw [h2, hψGLcoe, hΨ, haeval0]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have h0 := LaurentCompletionPresentation.coefficient_eq p 0 t ((LaurentCompletionPresentation.degreeEquiv p (((0 : ℕ) : ℤ) * 2 + t * degA)).symm y) b hb.symm
        rw [LinearEquiv.apply_symm_apply] at h0
        rw [h0]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · have h1 := LaurentCompletionPresentation.coefficient_eq_zero p j t w ((LaurentCompletionPresentation.degreeEquiv p w).symm (φdeg w y)) hw
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [h1]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl]
        have hw' : w ≠ ((0 : ℕ) : ℤ) * 2 + t * degA := by simpa using hw
        have h0 := LaurentCompletionPresentation.coefficient_eq_zero p 0 t w ((LaurentCompletionPresentation.degreeEquiv p w).symm y) hw'
        rw [LinearEquiv.apply_symm_apply] at h0
        exact h0.symm
      · rw [ite_eq_right hj]
  · -- the unit
    have hsymm1 : (LaurentCompletionPresentation.degreeEquiv p 0).symm ⟨1, LaurentCompletionPresentation.one_mem p⟩ =
        TauCeti.ModuleTower.toLimQuotients (KL 0) (hKL 0) (⟨1, hGLone⟩ : GLw 0) := by
      apply EquivLike.injective (LaurentCompletionPresentation.degreeEquiv p 0)
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      have h := LaurentCompletionPresentation.polynomialMap_eq p 0 ⟨1, hGLone⟩
      have h1 : LaurentCompletionPresentation.polynomialMap p (1 : LaurentPolynomial (Polynomial R)) = 1 := map_one _
      exact h1.symm.trans h
    apply EquivLike.injective (LaurentCompletionPresentation.degreeEquiv p 0).symm
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
    have hrep : (TauCeti.ModuleTower.quotientsπ (KL 0) (hKL 0) n) (⟨1, hGLone⟩ : GLw 0) =
        ((LaurentCompletionPresentation.degreeEquiv p 0).symm ⟨1, LaurentCompletionPresentation.one_mem p⟩).1 n := by
      rw [hsymm1, ← TauCeti.ModuleTower.limπ_apply]
      exact (LinearMap.congr_fun (TauCeti.ModuleTower.limπ_comp_toLimQuotients (J := KL 0) (hKL 0) n)
        (⟨1, hGLone⟩ : GLw 0)).symm
    rw [hseq 0 ⟨1, LaurentCompletionPresentation.one_mem p⟩ n ⟨1, hGLone⟩ hrep, ← hrep]
    congr 1
    apply Subtype.ext
    rw [hψGLcoe]
    exact map_one _
  · -- scalars
    intro r0
    have hsymm1 : (LaurentCompletionPresentation.degreeEquiv p 0).symm ⟨algebraMap R K0 r0, LaurentCompletionPresentation.algebraMap_mem p r0⟩ =
        TauCeti.ModuleTower.toLimQuotients (KL 0) (hKL 0) (⟨algebraMap R
          (LaurentPolynomial (Polynomial R)) r0, hGLalg r0⟩ : GLw 0) := by
      apply EquivLike.injective (LaurentCompletionPresentation.degreeEquiv p 0)
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      have h := LaurentCompletionPresentation.polynomialMap_eq p 0 ⟨algebraMap R (LaurentPolynomial (Polynomial R)) r0,
        hGLalg r0⟩
      have h1 : LaurentCompletionPresentation.polynomialMap p (algebraMap R (LaurentPolynomial (Polynomial R)) r0) =
          algebraMap R K0 r0 := AlgHom.commutes _ _
      exact h1.symm.trans h
    apply EquivLike.injective (LaurentCompletionPresentation.degreeEquiv p 0).symm
    apply TauCeti.ModuleTower.lim_ext
    intro n
    rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
    have hrep : (TauCeti.ModuleTower.quotientsπ (KL 0) (hKL 0) n)
          (⟨algebraMap R (LaurentPolynomial (Polynomial R)) r0, hGLalg r0⟩ : GLw 0) =
        ((LaurentCompletionPresentation.degreeEquiv p 0).symm ⟨algebraMap R K0 r0, LaurentCompletionPresentation.algebraMap_mem p r0⟩).1 n := by
      rw [hsymm1, ← TauCeti.ModuleTower.limπ_apply]
      exact (LinearMap.congr_fun (TauCeti.ModuleTower.limπ_comp_toLimQuotients (J := KL 0) (hKL 0) n)
        (⟨algebraMap R (LaurentPolynomial (Polynomial R)) r0, hGLalg r0⟩ : GLw 0)).symm
    rw [hseq 0 _ n ⟨algebraMap R (LaurentPolynomial (Polynomial R)) r0, hGLalg r0⟩ hrep,
      ← hrep]
    congr 1
    apply Subtype.ext
    rw [hψGLcoe]
    exact AlgHom.commutes _ _

end HodgeAtoms
