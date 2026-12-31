module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Smooth.Locus

public section

open MvPolynomial

/-- Easy direction of the Jacobian criterion for one hypersurface in `𝔸⁵_ℂ`: if
`ℂ → ℂ[y₁, …, y₅]/(f)` is smooth at the maximal ideal of the point `a` of `f = 0`, some partial
derivative of `f` does not vanish at `a`.

Proof: if every partial vanishes at `a`, let `P_M` be the local ring of `ℂ[y]` at `a` and
`B = P_M/(f·𝔪)`. The ideal `J = (f)` of `B` is square-zero and killed by `𝔪`. Formal
smoothness lifts `S_{m_a} → B/J` to `B`; the difference of the two resulting maps `ℂ[y] → B` is a
derivation into `J`, which sends `f` to `Σ ∂ᵢf • D yᵢ = 0`. So `f = 0` in `B`, i.e.
`f ∈ f·𝔪`, and `f = 0` by Nakayama in the domain `P_M`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.affine_hypersurface_jacobian"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.affine_hypersurface_jacobian»
    (f : MvPolynomial (Fin 5) ℂ) (hf : f ≠ 0) (a : Fin 5 → ℂ) (ha : eval a f = 0)
    (hsmooth :
      haveI := RingHom.ker_isPrime (Ideal.Quotient.lift (Ideal.span {f}) (eval a)
        (fun g hg => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
          rw [map_mul, ha, mul_zero]))
      Algebra.IsSmoothAt ℂ (RingHom.ker (Ideal.Quotient.lift (Ideal.span {f}) (eval a)
        (fun g hg => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
          rw [map_mul, ha, mul_zero])))) :
    ∃ i : Fin 5, eval a (pderiv i f) ≠ 0 := by
  by_contra hcon
  simp only [ne_eq, not_exists, not_not] at hcon
  set m := RingHom.ker (Ideal.Quotient.lift (Ideal.span {f}) (eval a)
      (fun g hg => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
        rw [map_mul, ha, mul_zero])) with hm
  have : m.IsPrime := RingHom.ker_isPrime _
  have : Algebra.FormallySmooth ℂ (Localization.AtPrime m) := hsmooth
  -- the core argument, over any `ℂ[y]`-algebra `R` in which polynomials not vanishing at `a`
  -- become units and those vanishing at `a` land in an ideal `Mx`
  have key : ∀ (A : Type) [CommRing A] [Algebra (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) A]
      [Algebra ℂ A] [IsScalarTower ℂ (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) A]
      [IsLocalization.AtPrime A m] [Algebra.FormallySmooth ℂ A]
      (R : Type) [CommRing R] [Algebra (MvPolynomial (Fin 5) ℂ) R] [Algebra ℂ R]
      [IsScalarTower ℂ (MvPolynomial (Fin 5) ℂ) R] (Mx : Ideal R),
      (∀ p, eval a p = 0 → algebraMap _ R p ∈ Mx) →
      (∀ p, eval a p ≠ 0 → IsUnit (algebraMap _ R p)) →
      algebraMap _ R f ∈ Ideal.span {algebraMap _ R f} * Mx := by
    intro A _ _ _ _ _ _ R _ _ _ _ Mx hmem hunitR
    set fM := algebraMap (MvPolynomial (Fin 5) ℂ) R f with hfMdef
    have hfM : fM ∈ Mx := hmem f ha
    set K : Ideal R := Ideal.span {fM} * Mx with hK
    set J : Ideal (R ⧸ K) := Ideal.span {Ideal.Quotient.mk K fM} with hJ
    have hI : J ^ 2 = ⊥ := by
      rw [hJ, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hfM
    have hB : ∀ p : MvPolynomial (Fin 5) ℂ, algebraMap _ (R ⧸ K) p =
        Ideal.Quotient.mk K (algebraMap _ R p) := fun _ => rfl
    have hBJ : ∀ p : MvPolynomial (Fin 5) ℂ, algebraMap _ ((R ⧸ K) ⧸ J) p =
        Ideal.Quotient.mk J (Ideal.Quotient.mk K (algebraMap _ R p)) := fun _ => rfl
    -- the map `S → B/J` and its extension to the localization `S_m`
    let g0 : (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) →ₐ[ℂ] (R ⧸ K) ⧸ J :=
      Ideal.Quotient.liftₐ (Ideal.span {f})
        (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 5) ℂ) ((R ⧸ K) ⧸ J))
        (fun g hg => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
          rw [IsScalarTower.coe_toAlgHom', map_mul, hBJ f, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton_self _), mul_zero])
    have hunit : ∀ y : m.primeCompl, IsUnit (g0 y) := by
      rintro ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hp : eval a p ≠ 0 := fun h => hy (RingHom.mem_ker.mpr (by
        rw [Ideal.Quotient.lift_mk]; exact h))
      have : g0 (Ideal.Quotient.mk _ p) = algebraMap _ ((R ⧸ K) ⧸ J) p := rfl
      rw [this, hBJ]
      exact ((hunitR p hp).map (Ideal.Quotient.mk K)).map (Ideal.Quotient.mk J)
    let g : A →ₐ[ℂ] (R ⧸ K) ⧸ J := IsLocalization.liftAlgHom (M := m.primeCompl) hunit
    let σ : A →ₐ[ℂ] R ⧸ K := Algebra.FormallySmooth.lift J ⟨2, hI⟩ g
    let ψ : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] A :=
      (IsScalarTower.toAlgHom ℂ _ A).comp
        (Ideal.Quotient.mkₐ ℂ (Ideal.span {f}))
    let φ1 : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] R ⧸ K := σ.comp ψ
    have e : (Ideal.Quotient.mkₐ ℂ J).comp φ1 =
        IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 5) ℂ) ((R ⧸ K) ⧸ J) := by
      ext p
      have h1 := Algebra.FormallySmooth.mk_lift (R := ℂ) J ⟨2, hI⟩ g (ψ (X p))
      change Ideal.Quotient.mk J (σ (ψ (X p))) = _
      rw [h1]
      change IsLocalization.lift hunit (algebraMap _ A (Ideal.Quotient.mk _ (X p))) = _
      rw [IsLocalization.lift_eq]
      rfl
    let D := derivationToSquareZeroOfLift J hI φ1 e
    have hDf : (D f : R ⧸ K) = - algebraMap _ _ f := by
      rw [derivationToSquareZeroOfLift_apply]
      have : ψ f = 0 := by
        simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      simp [φ1, this]
    -- expansion of a derivation on a polynomial ring
    have hexp : ∀ p : MvPolynomial (Fin 5) ℂ, D p = ∑ i, pderiv i p • D (X i) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
      | mul_X p j hp =>
        simp only [Derivation.leibniz, hp, pderiv_X, Finset.smul_sum, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, mul_smul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hterm : ∀ i, ((pderiv i f • D (X i) : J) : R ⧸ K) = 0 := by
      intro i
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (D (X i)).2
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, ← hc, hB, ← mul_assoc,
        mul_right_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr, zero_mul]
      rw [mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmem _ (hcon i))
    have h2 : (D f : R ⧸ K) = 0 := by
      rw [hexp f, Submodule.coe_sum]
      exact Finset.sum_eq_zero fun i _ => hterm i
    rw [hDf, neg_eq_zero, hB, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  set M : Ideal (MvPolynomial (Fin 5) ℂ) := RingHom.ker (eval a) with hM
  have : M.IsPrime := RingHom.ker_isPrime _
  have hf0 := key (Localization.AtPrime m) (Localization.AtPrime M) (IsLocalRing.maximalIdeal (Localization.AtPrime M))
    (fun p hp => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ M p).mpr
      (RingHom.mem_ker.mpr hp))
    (fun p hp => IsLocalization.map_units (Localization.AtPrime M)
      (⟨p, fun h => hp (RingHom.mem_ker.mp h)⟩ : M.primeCompl))
  set fM := algebraMap (MvPolynomial (Fin 5) ℂ) (Localization.AtPrime M) f with hfMdef
  obtain ⟨z, hz, hzf⟩ := Ideal.mem_span_singleton_mul.mp hf0
  have hunit' : IsUnit (1 - z) := by
    by_contra h
    exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime M)).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ h hz))
  have hfM0 : fM = 0 := by
    have : fM * (1 - z) = 0 := by rw [mul_sub, mul_one, hzf, sub_self]
    exact (hunit'.mul_left_eq_zero).mp this
  exact hf ((IsLocalization.injective (Localization.AtPrime M)
    M.primeCompl_le_nonZeroDivisors) (by rw [map_zero]; exact hfM0))
