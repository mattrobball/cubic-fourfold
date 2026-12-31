module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Flat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.toric_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.linear_form
import TauCeti.Geometry.Toric.Algebraic.Normal
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The charts of a toroidal morphism over a flat affine base

Let `f` be, over an open `O`, the pullback of the toric morphism of a subdivision at a cell along
`b : O ⟶ 𝔸`, and let `Spec R ⟶ O` be such that `R` is a flat domain over the coordinate ring of
`𝔸`. The charts of the pullback of `f` to `Spec R` are the spectra of domains generated over `R`
by the Laurent monomials which are nonnegative on a cone.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric MvPolynomial
open scoped TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- **A chart of a toroidal morphism over a flat affine base.** Suppose that over the open `O` the
morphism `f` is the pullback of the toric morphism of `Δ` at the cell `c` along `b`, and let
`jO : Spec R ⟶ O` with `R` a flat domain over `ℂ[t_r]` compatible with `b`. For every cone `σ` of
`Δ` at `c` there is an open chart `Spec T` of the pullback of `f` to `Spec R`, with `T` a domain
containing `R`, in which every Laurent monomial nonnegative on `σ` is regular and every element has
a monomial denominator. -/
theorem exists_toric_chart_of_flat {X W : Scheme.{0}} (f : W ⟶ X) (O : X.Opens)
    {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]
    (b : O.toScheme ⟶ 𝔸(K.rays c; 𝐒))
    (q : (f ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization)
    (hq : IsPullback (f ∣_ O) q b (Δ.toricMap c).left)
    (R : Type) [CommRing R] [IsDomain R] [Algebra (MvPolynomial (K.rays c) ℂ) R]
    [Module.Flat (MvPolynomial (K.rays c) ℂ) R]
    (jO : Spec (.of R) ⟶ O.toScheme)
    (hjO : jO ≫ b = Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (K.rays c) ℂ) R)) ≫
      (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv)
    (σ : (Δ.fan c).cones) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra R T),
      Function.Injective (algebraMap R T) ∧
      (∃ κ : Spec (.of T) ⟶ pullback (jO ≫ O.ι) f, IsOpenImmersion κ ∧
        κ ≫ pullback.fst (jO ≫ O.ι) f = Spec.map (CommRingCat.ofHom (algebraMap R T))) ∧
      (∀ s : K.rays c → ℤ, (∀ v ∈ σ.1, 0 ≤ ∑ i, (s i : ℝ) * v i) → ∃ β : T,
        algebraMap R T (algebraMap (MvPolynomial (K.rays c) ℂ) R
            (monomial (Finsupp.equivFunOnFinite.symm fun i => (-s i).toNat) 1)) * β =
          algebraMap R T (algebraMap (MvPolynomial (K.rays c) ℂ) R
            (monomial (Finsupp.equivFunOnFinite.symm fun i => (s i).toNat) 1))) ∧
      ∀ t : T, ∃ (M : K.rays c →₀ ℕ) (r : R),
        r ∈ (Ideal.span ((fun a => monomial a (1 : ℂ)) ''
          {a | ∀ u : K.rays c → ℕ, (fun i => (u i : ℝ)) ∈ σ.1 →
            Finsupp.weight u M ≤ Finsupp.weight u a})).map
          (algebraMap (MvPolynomial (K.rays c) ℂ) R) ∧
        algebraMap R T (algebraMap (MvPolynomial (K.rays c) ℂ) R (monomial M 1)) * t =
          algebraMap R T r := by
  classical
  set P := MvPolynomial (K.rays c) ℂ with hP
  have hg := exists_coordCharacter Δ c σ
  obtain ⟨g, hg⟩ := hg
  set A := affineCoordinateRing (Δ.fan c).lattice σ.1 with hA
  let μ : P →ₐ[ℂ] A := monomialHom ℂ g
  letI : Algebra P A := μ.toRingHom.toAlgebra
  have hPA : ∀ p : P, algebraMap P A p = μ p := fun _ => rfl
  -- the values of a character on the coordinate vectors
  let ev : dualSemigroup (Δ.fan c).lattice σ.1 → K.rays c → ℤ :=
    fun χ i => (χ : (K.rays c → ℤ) →+ ℤ) (Pi.single i 1)
  have hev0 : ∀ i, ev 0 i = 0 := fun i => rfl
  have hevadd : ∀ χ ψ i, ev (χ + ψ) i = ev χ i + ev ψ i := fun χ ψ i => rfl
  have hevg : ∀ r i, ev (g r) i = if i = r then 1 else 0 := by
    intro r i
    change (g r : (K.rays c → ℤ) →+ ℤ) (Pi.single i 1) = _
    rw [hg r]
    change (Pi.basisFun ℤ (K.rays c)).repr (Pi.single i 1) r = _
    rw [Pi.basisFun_repr, Pi.single_apply]
    simp only [eq_comm]
  have hevsum : ∀ (m : K.rays c → ℕ) i, ev (∑ r, m r • g r) i = m i := by
    intro m i
    have h1 : ev (∑ r, m r • g r) i = ∑ r, (m r : ℤ) * ev (g r) i := by
      change ((∑ r, m r • g r : dualSemigroup (Δ.fan c).lattice σ.1) :
        (K.rays c → ℤ) →+ ℤ) (Pi.single i 1) = _
      rw [AddSubmonoidClass.coe_finsetSum, AddMonoidHom.finsetSum_apply]
      exact Finset.sum_congr rfl fun r _ => by
        rw [AddSubmonoidClass.coe_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    rw [h1]
    simp [hevg]
  have hext : ∀ χ ψ : dualSemigroup (Δ.fan c).lattice σ.1, (∀ i, ev χ i = ev ψ i) → χ = ψ := by
    intro χ ψ h
    refine Subtype.ext (AddMonoidHom.functions_ext _ _ _ fun i n => ?_)
    have h1 : (Pi.single i n : K.rays c → ℤ) = n • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, map_zsmul]
    exact congrArg _ (h i)
  have hμ : ∀ m : K.rays c →₀ ℕ,
      μ (monomial m 1) = MonoidAlgebra.single (Multiplicative.ofAdd (∑ r, m r • g r)) 1 := by
    intro m
    change MvPolynomial.aeval (fun r => MonoidAlgebra.single (Multiplicative.ofAdd (g r)) (1 : ℂ))
      (monomial m 1) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp only [MonoidAlgebra.single_pow, one_pow]
    rw [MonoidAlgebra.prod_single, Finset.prod_const_one, ofAdd_sum]
    simp only [ofAdd_nsmul]
  -- the characters as elements of the fraction field
  let F := FractionRing R
  have hRF : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  let x : K.rays c → R := fun i => algebraMap P R (MvPolynomial.X i)
  have hPR : Function.Injective (algebraMap P R) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    by_contra hp0
    have h1 := Module.Flat.lTensor_preserves_injective_linearMap (R := P) (M := R)
      (LinearMap.mulLeft P p) (fun a a' h => mul_left_cancel₀ hp0 h)
    have h2 : (1 : R) ⊗ₜ[P] (1 : P) = 0 := by
      refine h1 ?_
      rw [LinearMap.lTensor_tmul, map_zero, LinearMap.mulLeft_apply, mul_one,
        ← mul_one p, ← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, hp, zero_mul,
        TensorProduct.zero_tmul]
    have h3 := congrArg (TensorProduct.rid P R) h2
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h3
    exact one_ne_zero h3
  have hx : ∀ i, algebraMap R F (x i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ hRF).2 ((map_ne_zero_iff _ hPR).2 (MvPolynomial.X_ne_zero (R := ℂ) i))
  let χF : Multiplicative (dualSemigroup (Δ.fan c).lattice σ.1) →* F :=
    { toFun := fun χ => ∏ i, algebraMap R F (x i) ^ ev χ.toAdd i
      map_one' := by simp [hev0]
      map_mul' := fun a b => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [toAdd_mul, hevadd, zpow_add₀ (hx i)] }
  letI : Algebra ℂ F := ((algebraMap P F).comp MvPolynomial.C).toAlgebra
  let ψ : A →ₐ[ℂ] F := MonoidAlgebra.lift ℂ F _ χF
  have hPF : ∀ p : P, algebraMap P F p = algebraMap R F (algebraMap P R p) :=
    fun p => IsScalarTower.algebraMap_apply P R F p
  have hψμ : ψ.toRingHom.comp μ.toRingHom = algebraMap P F := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) fun r => ?_
    · change ψ (μ (MvPolynomial.C z)) = _
      rw [← MvPolynomial.algebraMap_eq, μ.commutes, ψ.commutes]
      rfl
    · change ψ (μ (MvPolynomial.X r)) = _
      have h1 : μ (MvPolynomial.X r) = MonoidAlgebra.single (Multiplicative.ofAdd (g r)) 1 :=
        MvPolynomial.aeval_X _ r
      rw [h1]
      refine (MonoidAlgebra.lift_single _ _ _).trans ?_
      rw [one_smul, hPF]
      change ∏ i, algebraMap R F (x i) ^ ev (g r) i = _
      rw [Finset.prod_eq_single r]
      · rw [hevg, ite_eq_left rfl, zpow_one]
      · intro i _ hi
        rw [hevg, ite_eq_right hi, zpow_zero]
      · exact fun h => absurd (Finset.mem_univ r) h
  let ψP : A →ₐ[P] F :=
    { ψ.toRingHom with commutes' := fun p => congrArg (fun k : P →+* F => k p) hψμ }
  set T := R ⊗[P] A with hT
  let ιT : T →ₐ[P] F := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom P R F) ψP
    fun _ _ => Commute.all _ _
  have hιR : ∀ r : R, ιT (algebraMap R T r) = algebraMap R F r := by
    intro r
    change ιT (r ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hRT : Function.Injective (algebraMap R T) := fun a a' h => hRF (by
    rw [← hιR, ← hιR, h])
  -- monomial denominators
  let J : (K.rays c →₀ ℕ) → Ideal P := fun M => Ideal.span ((fun a => monomial a (1 : ℂ)) ''
    {a | ∀ u : K.rays c → ℕ, (fun i => (u i : ℝ)) ∈ σ.1 → Finsupp.weight u M ≤ Finsupp.weight u a})
  have hJmul : ∀ (M N : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) →
      algebraMap P R (monomial N 1) * r ∈ (J (M + N)).map (algebraMap P R) := by
    intro M N r hr
    have h1 : (J M).map (algebraMap P R) * Ideal.span {algebraMap P R (monomial N 1)} ≤
        (J (M + N)).map (algebraMap P R) := by
      rw [← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_mul]
      refine Ideal.map_mono ?_
      simp only [J]
      rw [Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, rfl, rfl⟩
      change monomial a (1 : ℂ) * monomial N 1 ∈ _
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      refine Ideal.subset_span ⟨a + N, fun u hu => ?_, rfl⟩
      rw [map_add, map_add]
      exact Nat.add_le_add_right (ha u hu) _
    rw [mul_comm]
    exact h1 (Ideal.mul_mem_mul hr (Ideal.mem_span_singleton_self _))
  have hbal : ∀ (p : P) (r : R) (a : A),
      (algebraMap P R p * r) ⊗ₜ[P] a = r ⊗ₜ[P] (μ p * a) := by
    intro p r a
    rw [← Algebra.smul_def, ← hPA, ← Algebra.smul_def, TensorProduct.smul_tmul]
  have hden : ∀ t : T, ∃ (M : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) ∧
      algebraMap R T (algebraMap P R (monomial M 1)) * t = algebraMap R T r := by
    have hadd : ∀ t t' : T,
        (∃ (M : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) ∧
          algebraMap R T (algebraMap P R (monomial M 1)) * t = algebraMap R T r) →
        (∃ (M : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) ∧
          algebraMap R T (algebraMap P R (monomial M 1)) * t' = algebraMap R T r) →
        ∃ (M : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) ∧
          algebraMap R T (algebraMap P R (monomial M 1)) * (t + t') = algebraMap R T r := by
      rintro t t' ⟨M, r, hr, h⟩ ⟨N, r', hr', h'⟩
      refine ⟨M + N, algebraMap P R (monomial N 1) * r + algebraMap P R (monomial M 1) * r',
        Ideal.add_mem _ (hJmul M N r hr) (add_comm N M ▸ hJmul N M r' hr'), ?_⟩
      have h1 : (monomial (M + N) 1 : P) = monomial M 1 * monomial N 1 := by
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
      rw [h1]
      simp only [map_mul, map_add]
      linear_combination (algebraMap R T (algebraMap P R (monomial N 1))) * h +
        (algebraMap R T (algebraMap P R (monomial M 1))) * h'
    have hzero : ∃ (M : K.rays c →₀ ℕ) (r : R), r ∈ (J M).map (algebraMap P R) ∧
        algebraMap R T (algebraMap P R (monomial M 1)) * (0 : T) = algebraMap R T r :=
      ⟨0, 0, zero_mem _, by rw [mul_zero, map_zero]⟩
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact hzero
    | add t t' ht ht' => exact hadd t t' ht ht'
    | tmul r a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [TensorProduct.tmul_zero]; exact hzero
      | add a a' ha ha' => rw [TensorProduct.tmul_add]; exact hadd _ _ ha ha'
      | single χ z =>
        let M : K.rays c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-ev χ.toAdd i).toNat
        let N : K.rays c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (ev χ.toAdd i).toNat
        have hMN : (∑ i, M i • g i) + χ.toAdd = ∑ i, N i • g i := by
          refine hext _ _ fun i => ?_
          rw [hevadd, hevsum, hevsum]
          change ((-ev χ.toAdd i).toNat : ℤ) + ev χ.toAdd i = (ev χ.toAdd i).toNat
          omega
        refine ⟨M, algebraMap P R (MvPolynomial.C z * monomial N 1) * r, ?_, ?_⟩
        · refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _
            (Ideal.subset_span ⟨N, fun u hu => ?_, rfl⟩)))
          have h1 : 0 ≤ (Δ.fan c).lattice.realCharacter (χ.toAdd : (K.rays c → ℤ) →+ ℤ)
              (fun i => (u i : ℝ)) :=
            (mem_dualSemigroup _ _).1 χ.toAdd.2 hu
          rw [realCharacter_eq_sum_single] at h1
          have h2 : ∀ a : K.rays c →₀ ℕ, Finsupp.weight u a = ∑ i, a i * u i := by
            intro a
            rw [Finsupp.weight_apply]
            exact Finsupp.sum_fintype a (fun i n => n • u i) (fun i => zero_smul ℕ (u i))
          have h3 : ∑ i, (ev χ.toAdd i : ℝ) * (u i : ℝ) =
              (∑ i, (N i : ℝ) * u i) - ∑ i, (M i : ℝ) * u i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h4 : (ev χ.toAdd i : ℤ) = (N i : ℤ) - (M i : ℤ) :=
              (Int.toNat_sub_toNat_neg _).symm
            rw [h4, ← sub_mul]
            push_cast
            rfl
          change 0 ≤ ∑ i, (ev χ.toAdd i : ℝ) * (u i : ℝ) at h1
          rw [h3, sub_nonneg] at h1
          rw [h2, h2]
          exact_mod_cast h1
        · change (algebraMap P R (monomial M 1) ⊗ₜ[P] (1 : A)) *
              (r ⊗ₜ[P] MonoidAlgebra.single χ z) =
            (algebraMap P R (MvPolynomial.C z * monomial N 1) * r) ⊗ₜ[P] (1 : A)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hbal, hbal, mul_one, map_mul]
          have h1 : μ (MvPolynomial.C z) = algebraMap ℂ A z := by
            rw [← MvPolynomial.algebraMap_eq, μ.commutes]
          rw [h1, hμ, hμ, MonoidAlgebra.coe_algebraMap, Function.comp_apply]
          have h2 : ∀ (a b : Multiplicative (dualSemigroup (Δ.fan c).lattice σ.1)) (z w : ℂ),
              (MonoidAlgebra.single a z : A) * MonoidAlgebra.single b w =
                MonoidAlgebra.single (a * b) (z * w) :=
            fun a b z w => MonoidAlgebra.single_mul_single a b z w
          refine congrArg (fun a : A => r ⊗ₜ[P] a) ?_
          refine (h2 _ _ _ _).trans (Eq.trans ?_ (h2 _ _ _ _).symm)
          rw [one_mul, one_mul, mul_one, ← hMN, ofAdd_add, ofAdd_toAdd]
          rfl
  -- `T` is a domain
  have hAdom : IsDomain A := inferInstance
  have hιinj : Function.Injective ιT := by
    refine (injective_iff_map_eq_zero ιT).2 fun t ht => ?_
    obtain ⟨M, r, -, h⟩ := hden t
    have h1 := congrArg ιT h
    rw [map_mul, ht, mul_zero, hιR] at h1
    have hr : r = 0 := hRF (by rw [← h1, map_zero])
    rw [hr, map_zero] at h
    have h2 : μ (monomial M 1) ≠ 0 := by
      rw [hμ]
      intro h0
      exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 h0)
    have h3 := Module.Flat.lTensor_preserves_injective_linearMap (R := P) (M := R)
      (LinearMap.mulLeft P (μ (monomial M 1))) (fun a a' h => mul_left_cancel₀ h2 h)
    have h4 : ∀ t : T, LinearMap.lTensor R (LinearMap.mulLeft P (μ (monomial M 1))) t =
        algebraMap R T (algebraMap P R (monomial M 1)) * t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, mul_zero]
      | add a a' ha ha' => rw [map_add, ha, ha', mul_add]
      | tmul s a =>
        change s ⊗ₜ[P] (μ (monomial M 1) * a) =
          (algebraMap P R (monomial M 1) ⊗ₜ[P] (1 : A)) * (s ⊗ₜ[P] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hbal]
    exact h3 (show LinearMap.lTensor R (LinearMap.mulLeft P (μ (monomial M 1))) t =
      LinearMap.lTensor R (LinearMap.mulLeft P (μ (monomial M 1))) 0 by
        rw [map_zero, h4, h])
  have hTdom : IsDomain T := hιinj.isDomain ιT.toRingHom
  -- the chart
  let iL : R →+* T := Algebra.TensorProduct.includeLeftRingHom
  let iA : A →+* T := Algebra.TensorProduct.includeRight.toRingHom
  have hpush : IsPullback (Spec.map (CommRingCat.ofHom iL)) (Spec.map (CommRingCat.ofHom iA))
      (Spec.map (CommRingCat.ofHom (algebraMap P R)))
      (Spec.map (CommRingCat.ofHom (algebraMap P A))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct P R A)
  have hι : (Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left =
      Spec.map (CommRingCat.ofHom (algebraMap P A)) ≫
        (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv :=
    affineToricChartι_comp_toricMap Δ c σ hg
  have hbig : IsPullback (Spec.map (CommRingCat.ofHom iL)) (Spec.map (CommRingCat.ofHom iA))
      (jO ≫ b) ((Δ.fan c).affineToricChartι σ ≫ (Δ.toricMap c).left) := by
    have h := hpush.comp_mono (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv
    rw [← hjO] at h
    refine Eq.mp ?_ h
    exact congrArg (fun k => IsPullback (Spec.map (CommRingCat.ofHom iL))
      (Spec.map (CommRingCat.ofHom iA)) (jO ≫ b) k) hι.symm
  -- the pullback of `f` to `Spec R`
  have hrange : Set.range (pullback.snd (jO ≫ O.ι) f) ⊆ Set.range (f ⁻¹ᵁ O).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f (pullback.snd (jO ≫ O.ι) f y) ∈ O
    have h1 := congrArg (fun k : pullback (jO ≫ O.ι) f ⟶ X => k y)
      (pullback.condition (f := jO ≫ O.ι) (g := f))
    change O.ι (jO (pullback.fst (jO ≫ O.ι) f y)) = f (pullback.snd (jO ≫ O.ι) f y) at h1
    rw [← h1]
    exact (jO (pullback.fst (jO ≫ O.ι) f y)).2
  let y : pullback (jO ≫ O.ι) f ⟶ (f ⁻¹ᵁ O).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ O).ι (pullback.snd (jO ≫ O.ι) f) hrange
  have hy : y ≫ (f ⁻¹ᵁ O).ι = pullback.snd (jO ≫ O.ι) f := IsOpenImmersion.lift_fac _ _ _
  have hyf : y ≫ (f ∣_ O) = pullback.fst (jO ≫ O.ι) f ≫ jO := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hy,
      Category.assoc, pullback.condition]
  have hsq : IsPullback y (pullback.fst (jO ≫ O.ι) f) (f ∣_ O) jO := by
    refine IsPullback.of_right ?_ hyf (isPullback_morphismRestrict f O).flip
    rw [hy]
    exact (IsPullback.of_hasPullback (jO ≫ O.ι) f).flip
  have hS1 : IsPullback (pullback.fst (jO ≫ O.ι) f) (y ≫ q) (jO ≫ b) (Δ.toricMap c).left :=
    hsq.flip.paste_vert hq
  -- the map from `Spec T`
  have hw : (Spec.map (CommRingCat.ofHom iL)) ≫ (jO ≫ b) =
      (Spec.map (CommRingCat.ofHom iA) ≫ (Δ.fan c).affineToricChartι σ) ≫
        (Δ.toricMap c).left := by
    exact hbig.w.trans (Category.assoc _ _ _).symm
  let κ : Spec (.of T) ⟶ pullback (jO ≫ O.ι) f := hS1.lift _ _ hw
  have hκ1 : κ ≫ pullback.fst (jO ≫ O.ι) f = Spec.map (CommRingCat.ofHom iL) :=
    hS1.lift_fst _ _ _
  have hκ2 : κ ≫ (y ≫ q) = Spec.map (CommRingCat.ofHom iA) ≫ (Δ.fan c).affineToricChartι σ :=
    hS1.lift_snd _ _ _
  have hleft : IsPullback κ (Spec.map (CommRingCat.ofHom iA)) (y ≫ q)
      ((Δ.fan c).affineToricChartι σ) := by
    refine IsPullback.of_right ?_ hκ2 hS1
    rw [hκ1]
    exact hbig
  have hopen : IsOpenImmersion κ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hleft.flip inferInstance
  refine ⟨T, inferInstance, hTdom, inferInstance, hRT, ⟨κ, hopen, hκ1⟩, fun s hs => ?_,
    hden⟩
  -- Laurent monomials
  let φs : (K.rays c → ℤ) →+ ℤ := ∑ i, s i • (g i : (K.rays c → ℤ) →+ ℤ)
  have hgi : ∀ (i : K.rays c) (n : K.rays c → ℤ), (g i : (K.rays c → ℤ) →+ ℤ) n = n i := by
    intro i n
    rw [hg i]
    change (Pi.basisFun ℤ (K.rays c)).repr n i = n i
    rw [Pi.basisFun_repr]
  have hφs : φs ∈ dualSemigroup (Δ.fan c).lattice σ.1 := by
    rw [mem_dualSemigroup]
    intro v hv
    rw [realCharacter_eq_sum_single]
    have h1 : ∀ i, φs (Pi.single i 1) = s i := by
      intro i
      simp [φs, AddMonoidHom.finsetSum_apply, hgi, Pi.single_apply]
    simp only [h1]
    exact hs v hv
  let χs : dualSemigroup (Δ.fan c).lattice σ.1 := ⟨φs, hφs⟩
  have hχs : ∀ i, ev χs i = s i := by
    intro i
    change φs (Pi.single i 1) = s i
    simp [φs, AddMonoidHom.finsetSum_apply, hgi, Pi.single_apply]
  refine ⟨(1 : R) ⊗ₜ[P] MonoidAlgebra.single (Multiplicative.ofAdd χs) 1, ?_⟩
  set M : K.rays c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-s i).toNat
  set N : K.rays c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (s i).toNat
  have hMN : (∑ i, M i • g i) + χs = ∑ i, N i • g i := by
    refine hext _ _ fun i => ?_
    rw [hevadd, hevsum, hevsum, hχs]
    change ((-s i).toNat : ℤ) + s i = (s i).toNat
    omega
  change (algebraMap P R (monomial M 1) ⊗ₜ[P] (1 : A)) *
      ((1 : R) ⊗ₜ[P] MonoidAlgebra.single (Multiplicative.ofAdd χs) 1) =
    algebraMap P R (monomial N 1) ⊗ₜ[P] (1 : A)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    ← mul_one (algebraMap P R (monomial N 1)), hbal,
    show (algebraMap P R (monomial M 1)) = algebraMap P R (monomial M 1) * 1 from (mul_one _).symm,
    hbal, hμ, hμ, MonoidAlgebra.single_mul_single, one_mul, mul_one, ← hMN, ofAdd_add]

end HodgeAtoms
