module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.RingTheory.Spectrum.Prime.Polynomial
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

theorem trunc_invert_toLaurent {R : Type*} [CommRing R] (c : R[X]) :
    LaurentPolynomial.trunc (LaurentPolynomial.invert (toLaurent c)) = C (c.coeff 0) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, coeff_add, C_add]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, LaurentPolynomial.trunc_C_mul_T]
    rcases n with _ | n
    · simp
    · rw [ite_eq_right (by omega)]
      simp [coeff_monomial]

/-- Two polynomials `f(t)` and `g(1/t)` that are inverse to each other, with `f` dividing `t`,
`t` dividing `g` and `f(1) = 1`, are both the variable. -/
theorem eq_X_of_toLaurent_mul_invert {R : Type*} [CommRing R] {f g : R[X]} (hf : f ∣ X)
    (hg : X ∣ g) (h : toLaurent f * LaurentPolynomial.invert (toLaurent g) = 1)
    (h1 : f.eval 1 = 1) : f = X ∧ g = X := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, rfl⟩ := hg
  have e1 : toLaurent f * toLaurent b = LaurentPolynomial.T 1 := by
    rw [← map_mul, ← hb, Polynomial.toLaurent_X]
  have e2 : LaurentPolynomial.invert (toLaurent (X * c)) =
      LaurentPolynomial.T (-1) * LaurentPolynomial.invert (toLaurent c) := by
    rw [map_mul, map_mul, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  have e3 : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have key : toLaurent b = LaurentPolynomial.invert (toLaurent c) := by
    calc toLaurent b = toLaurent b *
          (toLaurent f * LaurentPolynomial.invert (toLaurent (X * c))) := by rw [h, mul_one]
      _ = (toLaurent f * toLaurent b) *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.invert (toLaurent c)) := by rw [e2]; ring
      _ = _ := by rw [e1, ← mul_assoc, e3, one_mul]
  have hbC : b = C (c.coeff 0) := by
    rw [← trunc_invert_toLaurent, ← key]
    exact (LaurentPolynomial.leftInverse_trunc_toLaurent b).symm
  have hc1 : c.coeff 0 = 1 := by
    have := congrArg (Polynomial.eval 1) hb
    rw [eval_mul, h1, hbC, eval_X, eval_C, one_mul] at this
    exact this.symm
  have hfX : f = X := by rw [hb, hbC, hc1, C_1, mul_one]
  refine ⟨hfX, ?_⟩
  have hcC : toLaurent c = 1 := by
    apply LaurentPolynomial.invert.injective
    rw [← key, hbC, hc1, C_1, map_one, map_one]
  have hc : c = 1 := Polynomial.toLaurent_injective (hcC.trans (map_one _).symm)
  rw [hc, mul_one]

/-- A morphism from an affine scheme into a chart of the projective line is given by its
coordinate. -/
theorem exists_eq_polynomialPoint {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (i : Fin 2) (ψ : Spec (.of B) ⟶ projectiveLine A)
    (hψ : ψ ≫ (projectiveLine A ↘ Spec (.of A)) = Spec.map (CommRingCat.ofHom f))
    (hr : Set.range ψ ⊆ Set.range (polynomialChartι A i)) :
    ∃ a, ψ = polynomialPoint A f i a := by
  let l := IsOpenImmersion.lift (polynomialChartι A i) ψ hr
  have hl : l ≫ polynomialChartι A i = ψ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨θ, hθ⟩ := Spec.map_surjective l
  refine ⟨θ.hom X, ?_⟩
  have hC : θ.hom.comp (algebraMap A A[X]) = f := by
    rw [← hl, ← hθ, Category.assoc, polynomialChartι_over, ← Spec.map_comp] at hψ
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hψ)
  have hθ' : θ = CommRingCat.ofHom (Polynomial.eval₂RingHom f (θ.hom X)) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      have := RingHom.congr_fun hC r
      simpa using this
    · simp
  rw [polynomialPoint_def, ← hl, ← hθ, ← hθ']

theorem polynomialPoint_mul_eq_one {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {a b : B} (h : polynomialPoint A f 0 a = polynomialPoint A f 1 b) : a * b = 1 := by
  have ha : IsUnit a := by
    by_contra hn
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hn
    let x : Spec (.of B) := (⟨m, hm.isPrime⟩ : PrimeSpectrum B)
    have hx := polynomialPoint_mem_range_polynomialChartι A f 1 b x
    rw [← h, polynomialPoint_mem_range_polynomialChartι_iff_of_ne A f (by decide)] at hx
    exact hx ham
  obtain ⟨c, hc⟩ := ha.exists_right_inv
  have h2 := polynomialPoint_rev_of_mul_eq_one A f 0 hc
  have h3 : polynomialPoint A f 1 b = polynomialPoint A f 1 c := h.symm.trans h2
  rw [polynomialPoint_injective A f 1 h3, hc]

theorem mem_range_of_isPullback {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback a b f g) (x : X) (hx : f x ∈ Set.range g) : x ∈ Set.range a := by
  have hx' : x ∈ Set.range (pullback.fst f g) := by
    rw [Scheme.Pullback.range_fst]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  refine ⟨h.isoPullback.inv y, ?_⟩
  rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]

theorem mem_range_zeroSection {A : Type u} [CommRing A] (y : projectiveLine A)
    (hy : y ∉ Set.range (polynomialChartι A 1)) :
    y ∈ Set.range (polynomialPoint A (RingHom.id A) 0 0) := by
  have hc : y ∈ Set.range (polynomialChartι A 0) ∪ Set.range (polynomialChartι A 1) := by
    rw [range_polynomialChartι_union_range_polynomialChartι]; trivial
  obtain ⟨q, rfl⟩ := hc.resolve_right hy
  have hq : X ∈ q.asIdeal := not_not.mp fun hn =>
    hy ((polynomialChartι_mem_range_iff A 0 q).mpr hn)
  have hz : (q : PrimeSpectrum A[X]) ∈ Set.range (PrimeSpectrum.comap (evalRingHom (0 : A))) := by
    rw [Polynomial.range_comap_evalRingHom_zero A]; exact hq
  obtain ⟨r, hr⟩ := hz
  refine ⟨r, ?_⟩
  have e : Polynomial.eval₂RingHom (RingHom.id A) (0 : A) = Polynomial.evalRingHom 0 := by
    ext <;> simp
  rw [polynomialPoint_def, e]
  let r' : Spec (.of A) := r
  have hr' : Spec.map (CommRingCat.ofHom (evalRingHom (0 : A))) r' = q := hr
  change (Spec.map (CommRingCat.ofHom (evalRingHom (0 : A))) ≫ polynomialChartι A 0) r' = _
  rw [Scheme.Hom.comp_apply, hr']

/-- **Rigidity of the projective line with three marked points.** A morphism `ℙ¹_R ⟶ ℙ¹_A` over
the base, under which the sections `0` and `∞` of the target pull back to the sections `0` and `∞`
of the source and which takes `1` to `1`, is the projection. -/
theorem eq_baseChangeProjection_of_isPullback {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (h : projectiveLine R ⟶ projectiveLine A)
    (hover : h ≫ (projectiveLine A ↘ Spec (.of A)) =
      (projectiveLine R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (h0 : IsPullback (polynomialPoint R (RingHom.id R) 0 0)
      (Spec.map (CommRingCat.ofHom (algebraMap A R))) h (polynomialPoint A (RingHom.id A) 0 0))
    (hinf : IsPullback (infinitySection R)
      (Spec.map (CommRingCat.ofHom (algebraMap A R))) h (infinitySection A))
    (h1 : polynomialPoint R (RingHom.id R) 0 1 ≫ h =
      Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫ polynomialPoint A (RingHom.id A) 0 1) :
    h = baseChangeProjection A R := by
  let c : A →+* R[X] := (C : R →+* R[X]).comp (algebraMap A R)
  have hov (i : Fin 2) : (polynomialChartι R i ≫ h) ≫ (projectiveLine A ↘ Spec (.of A)) =
      Spec.map (CommRingCat.ofHom c) := by
    rw [Category.assoc, hover, polynomialChartι_over_assoc, ← Spec.map_comp]
    rfl
  have hr0 : Set.range (polynomialChartι R 0 ≫ h) ⊆ Set.range (polynomialChartι A 0) := by
    rintro _ ⟨q, rfl⟩
    by_contra hn
    rw [Scheme.Hom.comp_apply] at hn
    have hm : h (polynomialChartι R 0 q) ∈ Set.range (infinitySection A) := by
      rw [range_infinitySection]; exact hn
    obtain ⟨x, hx⟩ := mem_range_of_isPullback hinf _ hm
    exact infinitySection_notMem_range_polynomialChartι R x ⟨q, hx.symm⟩
  have hr1 : Set.range (polynomialChartι R 1 ≫ h) ⊆ Set.range (polynomialChartι A 1) := by
    rintro _ ⟨q, rfl⟩
    by_contra hn
    rw [Scheme.Hom.comp_apply] at hn
    obtain ⟨x, hx⟩ := mem_range_of_isPullback h0 _ (mem_range_zeroSection _ hn)
    exact (polynomialPoint_mem_range_polynomialChartι_iff_of_ne R (RingHom.id R)
      (i := 0) (j := 1) (by decide) 0 x).1 ⟨q, hx.symm⟩ x.asIdeal.zero_mem
  obtain ⟨f, hf⟩ := exists_eq_polynomialPoint c 0 _ (hov 0) hr0
  obtain ⟨g, hg⟩ := exists_eq_polynomialPoint c 1 _ (hov 1) hr1
  -- the coordinate `g` vanishes at infinity
  have hXg : X ∣ g := by
    have e := hinf.w
    rw [infinitySection_def, Category.assoc, hg, ← polynomialPoint_zero, SpecMap_polynomialPoint,
      SpecMap_polynomialPoint, map_zero] at e
    have hc : (evalRingHom (0 : R)).comp c = (algebraMap A R).comp (RingHom.id A) := by
      ext a; simp [c]
    rw [hc] at e
    have := polynomialPoint_injective A _ 1 e
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact this
  -- the coordinate `f` generates the ideal of the zero section
  have hfX : f ∣ X := by
    let Q := R[X] ⧸ Ideal.span {f}
    let q : R[X] →+* Q := Ideal.Quotient.mk _
    have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)
    have w : (Spec.map (CommRingCat.ofHom q) ≫ polynomialChartι R 0) ≫ h =
        Spec.map (CommRingCat.ofHom (q.comp C)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫
            polynomialPoint A (RingHom.id A) 0 0 := by
      rw [Category.assoc, hf, SpecMap_polynomialPoint, SpecMap_polynomialPoint,
        SpecMap_polynomialPoint, hqf, map_zero, map_zero]
      rfl
    obtain ⟨l, hl, -⟩ := h0.exists_lift (Spec.map (CommRingCat.ofHom q) ≫ polynomialChartι R 0)
      (Spec.map (CommRingCat.ofHom (q.comp C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (by rw [w, Category.assoc])
    obtain ⟨lam, rfl⟩ := Spec.map_surjective l
    rw [polynomialPoint_def, ← Category.assoc, cancel_mono, ← Spec.map_comp] at hl
    have e := congrArg (fun m => (CommRingCat.Hom.hom m) (X : R[X])) (Spec.map_injective hl)
    have hqX : q X = 0 := by
      refine e.symm.trans ?_
      change lam.hom (Polynomial.eval₂RingHom (RingHom.id R) 0 X) = 0
      rw [coe_eval₂RingHom, eval₂_X, map_zero]
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hqX)
  -- the value at one
  have hf1 : f.eval 1 = 1 := by
    have e := h1
    rw [polynomialPoint_def, Category.assoc, hf, SpecMap_polynomialPoint,
      SpecMap_polynomialPoint, map_one] at e
    have hc : (Polynomial.eval₂RingHom (RingHom.id R) (1 : R)).comp c =
        (algebraMap A R).comp (RingHom.id A) := by
      ext a; simp [c]
    rw [hc] at e
    have := polynomialPoint_injective A _ 0 e
    simpa using this
  -- the two coordinates are inverse on the overlap
  have hfg : toLaurent f * LaurentPolynomial.invert (toLaurent g) = 1 := by
    let p0 : R[X] →+* LaurentPolynomial R := toLaurent
    let p1 : R[X] →+* LaurentPolynomial R :=
      (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp toLaurent
    have hcoef : p1.comp C = p0.comp C := by
      ext r
      simp [p0, p1]
    have hT : p0 X * p1 X = 1 := by
      change toLaurent X * LaurentPolynomial.invert (toLaurent X) = 1
      rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
      simp
    have hglue : Spec.map (CommRingCat.ofHom p0) ≫ polynomialChartι R 0 =
        Spec.map (CommRingCat.ofHom p1) ≫ polynomialChartι R 1 := by
      rw [← polynomialPoint_X, ← polynomialPoint_X, SpecMap_polynomialPoint,
        SpecMap_polynomialPoint, hcoef]
      exact polynomialPoint_rev_of_mul_eq_one R _ 0 hT
    have e : polynomialPoint A (p0.comp c) 0 (p0 f) = polynomialPoint A (p0.comp c) 1 (p1 g) := by
      have hc : p0.comp c = p1.comp c := by
        change p0.comp (C.comp _) = p1.comp (C.comp _)
        rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hcoef]
      calc _ = Spec.map (CommRingCat.ofHom p0) ≫ polynomialChartι R 0 ≫ h := by
            rw [hf, SpecMap_polynomialPoint]
        _ = Spec.map (CommRingCat.ofHom p1) ≫ polynomialChartι R 1 ≫ h := by
            rw [← Category.assoc, hglue, Category.assoc]
        _ = _ := by rw [hg, SpecMap_polynomialPoint, hc]
    exact polynomialPoint_mul_eq_one _ e
  obtain ⟨rfl, rfl⟩ := eq_X_of_toLaurent_mul_invert hfX hXg hfg hf1
  refine hom_ext_polynomialChartι R fun i => ?_
  have hb : polynomialChartι R i ≫ baseChangeProjection A R = polynomialPoint A c i X := by
    rw [← polynomialPoint_X, polynomialPoint_comp_baseChangeProjection]
  rw [hb]
  fin_cases i
  · exact hf
  · exact hg
end HodgeAtoms
