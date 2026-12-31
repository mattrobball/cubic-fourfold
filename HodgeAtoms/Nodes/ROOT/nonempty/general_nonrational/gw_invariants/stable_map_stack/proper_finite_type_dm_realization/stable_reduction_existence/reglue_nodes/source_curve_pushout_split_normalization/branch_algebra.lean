module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import StacksFrontier.AlgebraicGeometry.Curves.Node.Algebra
import Mathlib.RingTheory.Localization.Away.Basic
import StacksFrontier.AlgebraicGeometry.Curves.NodeNormalizationExactSequence
import StacksFrontier.AlgebraicGeometry.Curves.NodeQuadraticAlgebra.DegreeSeparable

public section

open IsLocalRing

universe u v

namespace HodgeAtoms.Stack

/-- A finite birational extension of a reduced ring by a product of integrally closed domains
(or zero rings) is the integral closure of the ring in its total ring of fractions. -/
theorem nonempty_algEquiv_integralClosure_of_birational {R : Type u} [CommRing R]
    {ι : Type*} (L : ι → Type v) [∀ i, CommRing (L i)] [∀ i, Algebra R (L i)]
    [Algebra.IsIntegral R (∀ i, L i)]
    (hL : ∀ i, Subsingleton (L i) ∨ (IsDomain (L i) ∧ IsIntegrallyClosed (L i)))
    (hinj : Function.Injective (algebraMap R (∀ i, L i)))
    (f : R) (hf : ∀ s : ∀ i, L i, algebraMap R (∀ i, L i) f * s = 0 → s = 0)
    (hbir : ∀ s : ∀ i, L i, ∃ (n : ℕ) (r : R),
      algebraMap R (∀ i, L i) r = algebraMap R (∀ i, L i) f ^ n * s) :
    Nonempty ((∀ i, L i) ≃ₐ[R] integralClosure R (FractionRing R)) := by
  classical
  have hfR : f ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply hinj
    rw [map_zero]
    refine hf _ ?_
    rw [← map_mul, mul_comm, hx, map_zero]
  have hunit : ∀ n : ℕ, IsUnit (algebraMap R (FractionRing R) f ^ n) := fun n =>
    (IsLocalization.map_units (FractionRing R) (⟨f, hfR⟩ : nonZeroDivisors R)).pow n
  have hfpow : ∀ (n : ℕ) (s : ∀ i, L i), algebraMap R (∀ i, L i) f ^ n * s = 0 → s = 0 := by
    intro n
    induction n with
    | zero => intro s h; simpa using h
    | succ n ih =>
      intro s h
      refine ih s (hf _ ?_)
      rw [← mul_assoc, ← pow_succ']
      exact h
  choose n r hr using hbir
  let φ : (∀ i, L i) → FractionRing R := fun s =>
    algebraMap R (FractionRing R) (r s) * Ring.inverse (algebraMap R (FractionRing R) f ^ n s)
  have hφ : ∀ (s : ∀ i, L i) (m : ℕ) (a : R),
      algebraMap R (∀ i, L i) a = algebraMap R (∀ i, L i) f ^ m * s →
      algebraMap R (FractionRing R) f ^ m * φ s = algebraMap R (FractionRing R) a := by
    intro s m a ha
    have h1 : f ^ n s * a = f ^ m * r s := by
      apply hinj
      rw [map_mul, map_mul, map_pow, map_pow, ha, hr]
      ring
    have h2 := congrArg (algebraMap R (FractionRing R)) h1
    rw [map_mul, map_mul, map_pow, map_pow] at h2
    have h3 := Ring.mul_inverse_cancel _ (hunit (n s))
    apply (hunit (n s)).mul_left_cancel
    simp only [φ]
    linear_combination (algebraMap R (FractionRing R) f ^ m *
      algebraMap R (FractionRing R) (r s)) * h3 - h2
  have hzero : ∀ (s : ∀ i, L i), φ s = 0 → s = 0 := by
    intro s hs
    have h1 := hφ s (n s) (r s) (hr s)
    rw [hs, mul_zero] at h1
    have h2 : r s = 0 := IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact h1.symm)
    refine hfpow (n s) s ?_
    rw [← hr, h2, map_zero]
  have halg : ∀ a : R, φ (algebraMap R (∀ i, L i) a) = algebraMap R (FractionRing R) a := by
    intro a
    have := hφ (algebraMap R (∀ i, L i) a) 0 a (by rw [pow_zero, one_mul])
    rwa [pow_zero, one_mul] at this
  have hmul : ∀ s t, φ (s * t) = φ s * φ t := by
    intro s t
    have h1 := hφ (s * t) (n s + n t) (r s * r t) (by rw [map_mul, hr, hr]; ring)
    apply (hunit (n s + n t)).mul_left_cancel
    rw [h1, map_mul, ← hφ s (n s) (r s) (hr s), ← hφ t (n t) (r t) (hr t)]
    ring
  have hadd : ∀ s t, φ (s + t) = φ s + φ t := by
    intro s t
    have h1 := hφ (s + t) (n s + n t) (f ^ n t * r s + f ^ n s * r t)
      (by rw [map_add, map_mul, map_mul, map_pow, map_pow, hr, hr]; ring)
    apply (hunit (n s + n t)).mul_left_cancel
    rw [h1, map_add, map_mul, map_mul, map_pow, map_pow, ← hφ s (n s) (r s) (hr s),
      ← hφ t (n t) (r t) (hr t)]
    ring
  let Φ : (∀ i, L i) →ₐ[R] FractionRing R :=
    { toFun := φ
      map_one' := by simpa using halg 1
      map_mul' := hmul
      map_zero' := by simpa using halg 0
      map_add' := hadd
      commutes' := halg }
  have hΦint : ∀ s, Φ s ∈ integralClosure R (FractionRing R) := fun s =>
    (Algebra.IsIntegral.isIntegral (R := R) s).map Φ
  let Ψ := Φ.codRestrict _ hΦint
  refine ⟨AlgEquiv.ofBijective Ψ ⟨?_, ?_⟩⟩
  · intro s t hst
    have h : Φ s = Φ t := congrArg Subtype.val hst
    have : Φ (s - t) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hzero _ this)
  · rintro ⟨t, ht⟩
    obtain ⟨⟨a, g, hg⟩, ha⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) t
    change IsLocalization.mk' (FractionRing R) a (⟨g, hg⟩ : nonZeroDivisors R) = t at ha
    have htg : t * algebraMap R (FractionRing R) g = algebraMap R (FractionRing R) a := by
      rw [← ha]
      exact IsLocalization.mk'_spec (FractionRing R) a ⟨g, hg⟩
    have hgunit : IsUnit (algebraMap R (FractionRing R) g) :=
      IsLocalization.map_units (FractionRing R) (⟨g, hg⟩ : nonZeroDivisors R)
    have hgS : ∀ s : ∀ i, L i, algebraMap R (∀ i, L i) g * s = 0 → s = 0 := by
      intro s hs
      refine hzero s ?_
      have h1 := congrArg Φ hs
      rw [map_mul, Φ.commutes, map_zero] at h1
      exact (hgunit.mul_right_eq_zero).mp h1
    have hdiv : ∀ i, ∃ s : L i, algebraMap R (L i) a = algebraMap R (L i) g * s := by
      intro i
      rcases hL i with hsub | ⟨hdom, hic⟩
      · exact ⟨0, Subsingleton.elim _ _⟩
      have hgi : algebraMap R (L i) g ≠ 0 := by
        intro h0
        have h1 := hgS (Pi.single i 1) (by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [h0]
          · simp [hj])
        have h2 := congrFun h1 i
        rw [Pi.single_eq_same] at h2
        exact one_ne_zero h2
      have hreg : ∀ x ∈ nonZeroDivisors R,
          algebraMap R (L i) x ∈ nonZeroDivisors (L i) := by
        intro x hx
        refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
        have hxunit : IsUnit (algebraMap R (FractionRing R) x) :=
          IsLocalization.map_units (FractionRing R) (⟨x, hx⟩ : nonZeroDivisors R)
        have h1 : algebraMap R (∀ i, L i) x * Pi.single i 1 = 0 := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [h0]
          · simp [hj]
        have h2 := congrArg Φ h1
        rw [map_mul, Φ.commutes, map_zero] at h2
        have h3 := congrFun (hzero _ ((hxunit.mul_right_eq_zero).mp h2)) i
        rw [Pi.single_eq_same] at h3
        exact one_ne_zero h3
      let j : FractionRing R →+* FractionRing (L i) :=
        IsLocalization.map (FractionRing (L i)) (algebraMap R (L i))
          (show nonZeroDivisors R ≤ (nonZeroDivisors (L i)).comap (algebraMap R (L i)) from hreg)
      have hj : ∀ x : R, j (algebraMap R (FractionRing R) x) =
          algebraMap (L i) (FractionRing (L i)) (algebraMap R (L i) x) :=
        fun x => IsLocalization.map_eq _ x
      have hint : IsIntegral (L i) (j t) := by
        obtain ⟨p, hp, hp0⟩ := ht
        refine ⟨p.map (algebraMap R (L i)), hp.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap (L i) (FractionRing (L i))).comp (algebraMap R (L i)) =
            j.comp (algebraMap R (FractionRing R)) := RingHom.ext fun x => (hj x).symm
        rw [hcomp, ← Polynomial.hom_eval₂, hp0, map_zero]
      obtain ⟨s, hs⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L i)).mp hint
      refine ⟨s, IsFractionRing.injective (L i) (FractionRing (L i)) ?_⟩
      rw [map_mul, hs, ← hj g, ← map_mul, mul_comm, htg, hj]
    choose s hs using hdiv
    have hsa : algebraMap R (∀ i, L i) a = algebraMap R (∀ i, L i) g * s := funext hs
    refine ⟨s, Subtype.ext ?_⟩
    change Φ s = t
    apply hgunit.mul_left_cancel
    rw [← Φ.commutes g, ← map_mul, ← hsa, Φ.commutes, ← htg, mul_comm, Φ.commutes]

/-- **The two branches of a split node.** Let `A` be a Noetherian nodal local algebra over `k`
and `S` an `A`-algebra identified with its normalization, every maximal ideal of which is the
kernel of a `k`-point. Then `S` has exactly two `k`-points, and an element on which they agree
comes from `A`. -/
theorem exists_two_points_of_split_node (k : Type u) (A : Type u) [Field k] [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] (hA : Stacks.Curves.IsNodalAlgebra k A)
    (S : Type v) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [Algebra.IsIntegral A S] (e : S ≃ₐ[A] integralClosure A (FractionRing A))
    (hmax : ∀ m : Ideal S, m.IsMaximal → ∃ ε : S →ₐ[k] k, m = RingHom.ker ε) :
    ∃ ε₁ ε₂ : S →ₐ[k] k, ε₁ ≠ ε₂ ∧ (∀ ε : S →ₐ[k] k, ε = ε₁ ∨ ε = ε₂) ∧
      ∀ s, ε₁ s = ε₂ s → s ∈ Set.range (algebraMap A S) := by
  classical
  have : IsReduced A := hA.2.1
  have hinj : Function.Injective (algebraMap A S) := by
    intro x y h
    have h1 := congrArg e h
    rw [e.commutes, e.commutes] at h1
    exact IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h1)
  have : Nontrivial S := hinj.nontrivial
  have hker : ∀ ε : S →ₐ[k] k, (RingHom.ker ε).IsMaximal := fun ε =>
    RingHom.ker_isMaximal_of_surjective ε fun c => ⟨algebraMap k S c, ε.commutes c⟩
  have hext : ∀ ε ε' : S →ₐ[k] k, RingHom.ker ε = RingHom.ker ε' → ε = ε' := by
    intro ε ε' h
    ext s
    have h1 : s - algebraMap k S (ε s) ∈ RingHom.ker ε := by simp [RingHom.mem_ker]
    rw [h, RingHom.mem_ker, map_sub, ε'.commutes, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  obtain ⟨ε₀, -⟩ := hmax m hm
  -- Every element of `A` is a constant modulo the maximal ideal.
  have hunder : (RingHom.ker ε₀).comap (algebraMap A S) = maximalIdeal A := by
    have := hker ε₀
    exact eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A S)
      (fun x => Algebra.IsIntegral.isIntegral x) (RingHom.ker ε₀))
  have hres : ∀ a : A, a - algebraMap k A (ε₀ (algebraMap A S a)) ∈ maximalIdeal A := by
    intro a
    rw [← hunder, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub,
      ← IsScalarTower.algebraMap_apply k A S, ε₀.commutes]
    exact sub_self _
  have hunder' : ∀ ε : S →ₐ[k] k, (RingHom.ker ε).comap (algebraMap A S) = maximalIdeal A := by
    intro ε
    have := hker ε
    exact eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A S)
      (fun x => Algebra.IsIntegral.isIntegral x) (RingHom.ker ε))
  have hagree : ∀ ε ε' : S →ₐ[k] k, ∀ a : A, ε (algebraMap A S a) = ε' (algebraMap A S a) := by
    intro ε ε' a
    have h : ∀ η : S →ₐ[k] k, η (algebraMap A S a) = ε₀ (algebraMap A S a) := by
      intro η
      have h1 := hres a
      rw [← hunder' η, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub,
        ← IsScalarTower.algebraMap_apply k A S, η.commutes, sub_eq_zero] at h1
      exact h1
    rw [h ε, h ε']
  have htwo : ∃ ε : S →ₐ[k] k, ε ≠ ε₀ := by
    by_contra hcon
    push Not at hcon
    let T := integralClosure A (FractionRing A)
    let I : Ideal T := (maximalIdeal A).map (algebraMap A T)
    let η : T →+* k := (ε₀ : S →+* k).comp (e.symm : T →+* S)
    have hηmax : (RingHom.ker η).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective η fun c =>
        ⟨e (algebraMap k S c), by simp [η]⟩
    have huniq : ∀ n : Ideal T, n.IsMaximal → n = RingHom.ker η := by
      intro n hn
      have : (n.comap (e : S →+* T)).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ e.surjective
      obtain ⟨ε, hε⟩ := hmax _ this
      rw [hcon ε] at hε
      ext t
      have h1 := SetLike.ext_iff.mp hε (e.symm t)
      simpa [η] using h1
    have hIle : I ≤ RingHom.ker η := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [← hunder' ε₀] at ha
      simpa [η, RingHom.mem_ker] using ha
    have hsep := Stacks.Curves.isSeparable_quadraticAlgebra_of_isNodalAlgebra k A hA
    have hfin := Stacks.Curves.finite_quadraticAlgebra_of_isNodalAlgebra k A hA
    have hrank := Stacks.Curves.finrank_quadraticAlgebra_of_isNodalAlgebra k A hA
    have hred : IsReduced (Stacks.Curves.quadraticAlgebra A) := by
      refine ⟨fun x hx => ?_⟩
      have hsx := Algebra.IsSeparable.isSeparable (ResidueField A) x
      obtain ⟨n, hn⟩ := hx
      have hdvd : minpoly (ResidueField A) x ∣ Polynomial.X ^ n :=
        minpoly.dvd _ _ (by simp [hn])
      obtain ⟨j, -, hj⟩ := (dvd_prime_pow Polynomial.prime_X n).mp hdvd
      have hsq : Squarefree (Polynomial.X ^ j : Polynomial (ResidueField A)) :=
        (Polynomial.Separable.squarefree hsx).squarefree_of_dvd hj.symm.dvd
      have hj1 : j ≤ 1 := by
        by_contra h
        refine Polynomial.not_isUnit_X (R := ResidueField A) (hsq _ ?_)
        rw [← sq]
        exact pow_dvd_pow _ (by omega)
      have h0 := minpoly.aeval (ResidueField A) x
      have hdj : minpoly (ResidueField A) x ∣ Polynomial.X := by
        refine hj.dvd.trans ?_
        simpa using pow_dvd_pow (Polynomial.X : Polynomial (ResidueField A)) hj1
      have := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdj h0
      simpa using this
    have hIeq : I = RingHom.ker η := by
      have hrad : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr hred
      rw [← hrad.radical, Ideal.radical_eq_sInf]
      apply le_antisymm
      · exact sInf_le ⟨hIle, hηmax.isPrime⟩
      · refine le_sInf fun P hP => ?_
        have := hP.2
        obtain ⟨n, hn, hPn⟩ := Ideal.exists_le_maximal P hP.2.ne_top
        have hPmax : P.IsMaximal := by
          have hIn : (maximalIdeal A) ≤ P.comap (algebraMap A T) :=
            Ideal.map_le_iff_le_comap.mp hP.1
          have hPm : (P.comap (algebraMap A T)).IsMaximal := by
            have h := (maximalIdeal.isMaximal A).eq_of_le
              (Ideal.IsPrime.ne_top inferInstance) hIn
            exact h ▸ maximalIdeal.isMaximal A
          exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A T)
            (fun x => Algebra.IsIntegral.isIntegral x) P hPm
        exact (huniq P hPmax).symm.le
    have hone : Module.finrank (ResidueField A) (Stacks.Curves.quadraticAlgebra A) ≤ 1 := by
      refine finrank_le_one (1 : Stacks.Curves.quadraticAlgebra A) fun q => ?_
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨residue A (algebraMap k A (η t)), ?_⟩
      rw [Algebra.smul_def, mul_one]
      change Ideal.Quotient.mk I (algebraMap A T (algebraMap k A (η t))) = Ideal.Quotient.mk I t
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hIeq, RingHom.mem_ker, map_sub, sub_eq_zero]
      change ε₀ (e.symm (algebraMap A T (algebraMap k A (η t)))) = η t
      rw [e.symm.commutes, ← IsScalarTower.algebraMap_apply k A S, ε₀.commutes]
      rfl
    omega
  obtain ⟨ε₁, hε₁⟩ := htwo
  have key : ∀ ε ε' : S →ₐ[k] k, ε ≠ ε' → ∀ s, ε s = ε' s → s ∈ Set.range (algebraMap A S) := by
    intro ε ε' hne s hs
    let η₁ : integralClosure A (FractionRing A) →ₐ[k] k :=
      ε.comp ((e.symm.restrictScalars k).toAlgHom)
    let η₂ : integralClosure A (FractionRing A) →ₐ[k] k :=
      ε'.comp ((e.symm.restrictScalars k).toAlgHom)
    have h1 : ∀ a : A, η₁ (algebraMap A _ a) = η₂ (algebraMap A _ a) := by
      intro a
      change ε (e.symm (algebraMap A _ a)) = ε' (e.symm (algebraMap A _ a))
      rw [e.symm.commutes]
      exact hagree ε ε' a
    have h2 : η₁ ≠ η₂ := by
      intro h
      refine hne (AlgHom.ext fun x => ?_)
      have := DFunLike.congr_fun h (e x)
      simpa [η₁, η₂] using this
    obtain ⟨a, ha⟩ := (Stacks.Curves.range_algebraMap_integralClosure_eq_equalizer k A hA
      η₁ η₂ h1 h2 (e s)).mp (by simpa [η₁, η₂] using hs)
    refine ⟨a, e.injective ?_⟩
    rw [e.commutes, ha]
  refine ⟨ε₀, ε₁, hε₁.symm, fun ε => ?_, key _ _ hε₁.symm⟩
  by_contra hcon
  push Not at hcon
  have hsepElem : ∀ η : S →ₐ[k] k, ε ≠ η → ∃ u : S, η u = 0 ∧ ε u ≠ 0 := by
    intro η h
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp h
    refine ⟨x - algebraMap k S (η x), by simp, ?_⟩
    rw [map_sub, ε.commutes]
    exact sub_ne_zero.mpr hx
  obtain ⟨a, ha0, ha1⟩ := hsepElem ε₀ hcon.1
  obtain ⟨b, hb0, hb1⟩ := hsepElem ε₁ hcon.2
  obtain ⟨c, hc⟩ := key ε₀ ε₁ hε₁.symm (a * b) (by simp [ha0, hb0])
  have h1 := hagree ε ε₀ c
  rw [hc] at h1
  rw [map_mul, map_mul, ha0, zero_mul] at h1
  exact mul_ne_zero ha1 hb1 h1

end HodgeAtoms.Stack
