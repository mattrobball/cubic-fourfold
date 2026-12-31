module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.SeparableClosure

public section

open Polynomial IntermediateField

namespace HodgeAtoms

/-
A finite extension `L/K` whose conjugates in an algebraic closure are separable over `L`,
and whose purely inseparable elements already lie in `K`, is separable over `K`. The
square-free orbit polynomial of each element therefore descends to a separable polynomial
over `K`, and `L ⊗[K] AlgebraicClosure K` is reduced.
-/

/-- If `L/K` is finite, every `K`-conjugate in an algebraic closure of `K` is separable
over `L`, and every purely inseparable element of `L` lies in `K`, then
`L ⊗[K] AlgebraicClosure K` is reduced. -/
@[blueprint "finite_extension_conjugate_tensor_reduced"]
theorem isReduced_tensorProduct_algebraicClosure_of_conjugate_separable
    {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    (hconj : ∀ (τ σ : L →ₐ[K] AlgebraicClosure K) (a : L),
      @IsSeparable L (AlgebraicClosure K) _ _ τ.toAlgebra (σ a))
    (hdesc : ∀ l : L,
      (∃ n : ℕ, l ^ (ringExpChar K ^ n) ∈ (algebraMap K L).range) →
      l ∈ (algebraMap K L).range) :
    IsReduced (TensorProduct K L (AlgebraicClosure K)) := by
  classical
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  suffices Algebra.IsSeparable K L by
    have hgeo : Algebra.IsGeometricallyReduced K L :=
      Stacks.Algebra.IsGeometricallyReduced.of_isSeparable K L
    have hred : IsReduced (TensorProduct K (AlgebraicClosure K) L) :=
      (Algebra.isGeometricallyReduced_field_iff K L).mp hgeo
    exact isReduced_of_injective
      (Algebra.TensorProduct.comm K L (AlgebraicClosure K)).toRingHom
      (Algebra.TensorProduct.comm K L (AlgebraicClosure K)).injective
  rw [Algebra.isSeparable_def]
  intro a
  by_cases hchar : ringExpChar K = 1
  · -- Exponential characteristic one: the base field is perfect.
    have : ExpChar K 1 := ringExpChar.of_eq hchar
    have : CharZero K := charZero_of_expChar_one' K
    exact Algebra.IsSeparable.isSeparable K a
  · -- Positive characteristic: descend the separable orbit polynomial.
    set p := ringExpChar K
    have hpExp : ExpChar K p := ringExpChar.expChar K
    have hp : Nat.Prime p := by
      rcases expChar_is_prime_or_one K p with hp | hp
      · exact hp
      · exact absurd hp hchar
    have : Fact p.Prime := ⟨hp⟩
    have : CharP K p := (expChar_prime_iff K hp).mp hpExp
    have hp0 : p ≠ 0 := hp.ne_zero
    let Ω := AlgebraicClosure K
    have : ExpChar Ω p :=
      expChar_of_injective_algebraMap (algebraMap K Ω).injective p
    have : CharP Ω p := (expChar_prime_iff Ω hp).mp (by infer_instance)
    have : PerfectRing Ω p := IsAlgClosed.perfectRing Ω p
    let m : K[X] := minpoly K a
    have hm_int : IsIntegral K a := IsIntegral.of_finite K a
    have hm_irr : Irreducible m := minpoly.irreducible hm_int
    obtain ⟨n, g, hg_sep, hg_exp⟩ :=
      Polynomial.exists_separable_of_irreducible p hm_irr hp0
    have hg_monic : g.Monic :=
      (monic_expand_iff (expChar_pow_pos K p n)).mp
        (hg_exp ▸ minpoly.monic hm_int)
    let gΩ : Polynomial Ω := g.map (algebraMap K Ω)
    have hgΩ_sep : gΩ.Separable := hg_sep.map
    have hgΩ_monic : gΩ.Monic := hg_monic.map (algebraMap K Ω)
    have hgΩ_split : gΩ.Splits := IsAlgClosed.splits gΩ
    have hgΩ_nodup : gΩ.roots.Nodup := nodup_roots hgΩ_sep
    have hgΩ_eq : gΩ = ∏ c ∈ gΩ.roots.toFinset, (X - C c) := by
      nth_rw 1 [hgΩ_split.eq_prod_roots_of_monic hgΩ_monic]
      rw [Finset.prod_eq_multiset_prod]
      have hval : gΩ.roots.toFinset.val = gΩ.roots := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self]
        exact hgΩ_nodup
      rw [hval]
    let e : Ω ≃+* Ω := (iterateFrobeniusEquiv Ω p n).symm
    have hepow (c : Ω) : e c ^ p ^ n = c := by
      rw [← iterateFrobeniusEquiv_def Ω p n]
      exact (iterateFrobeniusEquiv Ω p n).apply_symm_apply c
    let croots : Finset Ω := gΩ.roots.toFinset
    let sroots : Finset Ω := croots.image e
    have heinj : Function.Injective e := e.injective
    let F : Polynomial Ω := ∏ b ∈ sroots, (X - C b)
    have hFeq : F = ∏ c ∈ croots, (X - C (e c)) := by
      simp [F, sroots]
    have hFpow : F ^ p ^ n = m.map (algebraMap K Ω) := by
      have hpoly : ExpChar (Polynomial Ω) p :=
        expChar_of_injective_algebraMap (C_injective (R := Ω)) p
      have hlin (c : Ω) : (X - C (e c)) ^ p ^ n = expand Ω (p ^ n) (X - C c) := by
        have hsub := sub_pow_expChar_pow (p := p) (X : Polynomial Ω) (C (e c)) n
        rw [hsub, ← map_pow C (e c) (p ^ n), hepow c]
        rw [show expand Ω (p ^ n) (X - C c) = X ^ p ^ n - C c by
          rw [map_sub, expand_X, expand_C]]
      have hprod : (∏ c ∈ croots, (X - C (e c))) ^ p ^ n =
          ∏ c ∈ croots, expand Ω (p ^ n) (X - C c) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun c _ => hlin c
      rw [hFeq, hprod]
      rw [← map_prod (expand Ω (p ^ n))]
      rw [← hgΩ_eq]
      rw [← map_expand]
      rw [hg_exp]
    have hFsep : F.Separable := by
      rw [hFeq, separable_prod_X_sub_C_iff']
      intro x hx y hy hxy
      exact heinj hxy
    -- A fixed embedding, used as the `L`-algebra structure on `Ω`.
    let τ : L →ₐ[K] Ω := IsAlgClosed.lift
    let : Algebra L Ω := τ.toAlgebra
    have hsplit_all : ∀ s : L,
        IsIntegral K s ∧ ((minpoly K s).map (algebraMap K Ω)).Splits :=
      fun s => ⟨IsIntegral.of_finite K s, IsAlgClosed.splits _⟩
    have hroots_sep : ∀ b ∈ sroots, IsSeparable L b := by
      intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      have hroot : aeval (e c) m = 0 := by
        have hFe : F.eval (e c) = 0 := by
          rw [hFeq, eval_prod]
          exact Finset.prod_eq_zero hc (by simp)
        rw [← eval_map_algebraMap, ← hFpow, eval_pow, hFe, zero_pow]
        exact (expChar_pow_pos (R := Ω) p n).ne'
      obtain ⟨σ, hσ⟩ :=
        IntermediateField.exists_algHom_of_splits_of_aeval hsplit_all hroot
      rw [← hσ]
      exact hconj τ σ a
    have hFmon : F.Monic := by
      rw [hFeq]
      exact monic_prod_X_sub_C e croots
    have hsplitF : F.Splits :=
      hFeq ▸ Splits.prod (fun c _ => Splits.X_sub_C (e c))
    have hroot_sep : ∀ r ∈ F.roots, IsSeparable L r := by
      intro r hr
      have hr' : F.eval r = 0 := (mem_roots hFmon.ne_zero).mp hr
      rw [hFeq, eval_prod] at hr'
      obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.mp hr'
      have hrEq : r = e c := by
        have : r - e c = 0 := by simpa [eval_sub, eval_X, eval_C] using hc0
        exact sub_eq_zero.mp this
      rw [hrEq]
      exact hroots_sep _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    have hlift : F ∈ lifts (algebraMap (↥(separableClosure L Ω)) Ω) :=
      Splits.mem_lift_of_roots_mem_range hsplitF hFmon _
        fun r hr => by
          refine ⟨⟨r, mem_separableClosure_iff.mpr (hroot_sep r hr)⟩, ?_⟩
          rfl
    have hcoeff_sep : ∀ i, IsSeparable L (F.coeff i) := by
      intro i
      rw [lifts_iff_coeff_lifts] at hlift
      obtain ⟨s, hs⟩ := hlift i
      rw [← hs]
      simpa using (mem_separableClosure_iff.mp s.2)
    have hpow_coeff : ∀ i, (F.coeff i) ^ p ^ n = algebraMap K Ω (m.coeff (i * p ^ n)) := by
      intro i
      have hfr := map_iterateFrobenius_expand p F n
      rw [hFpow] at hfr
      have hco := congrArg (fun q : Polynomial Ω => q.coeff (i * p ^ n)) hfr
      rw [coeff_map, coeff_expand (expChar_pow_pos (R := Ω) p n), coeff_map] at hco
      have hdiv : p ^ n ∣ i * p ^ n := ⟨i, Nat.mul_comm _ _⟩
      rw [ite_eq_left hdiv, Nat.mul_div_left i (expChar_pow_pos (R := Ω) p n)] at hco
      rw [← coe_iterateFrobeniusEquiv, iterateFrobeniusEquiv_def] at hco
      exact hco
    have hcoeffK : ∀ i, ∃ k : K, algebraMap K Ω k = F.coeff i := by
      intro i
      have hsep_mem : F.coeff i ∈ separableClosure L Ω :=
        mem_separableClosure_iff.mpr (hcoeff_sep i)
      have hperf_mem : F.coeff i ∈ perfectClosure L Ω := by
        rw [mem_perfectClosure_iff]
        refine ⟨n, ?_⟩
        rw [show ringExpChar L = p by
          have : ExpChar L p :=
            expChar_of_injective_algebraMap (algebraMap K L).injective p
          exact ringExpChar.eq L p]
        rw [hpow_coeff i, ← τ.commutes]
        exact ⟨algebraMap K L (m.coeff (i * p ^ n)), rfl⟩
      have hbot : F.coeff i ∈ (⊥ : IntermediateField L Ω) := by
        rw [← separableClosure_inf_perfectClosure]
        exact mem_inf.mpr ⟨hsep_mem, hperf_mem⟩
      rw [mem_bot] at hbot
      obtain ⟨l, hl⟩ := hbot
      have hlpow : l ^ p ^ n ∈ (algebraMap K L).range := by
        refine ⟨m.coeff (i * p ^ n), ?_⟩
        apply (algebraMap L Ω).injective
        rw [map_pow, hl, hpow_coeff i, RingHom.algebraMap_toAlgebra τ.toRingHom]
        exact τ.commutes _
      have hlK := hdesc l ⟨n, by simpa [p] using hlpow⟩
      obtain ⟨k, hk⟩ := hlK
      refine ⟨k, ?_⟩
      rw [← hl, ← hk, RingHom.algebraMap_toAlgebra τ.toRingHom]
      exact (τ.commutes k).symm
    choose kOf hkOf using hcoeffK
    let FK : Polynomial K := ∑ i ∈ Finset.range (F.natDegree + 1), C (kOf i) * X ^ i
    have hFK : FK.map (algebraMap K Ω) = F := by
      ext i
      rw [coeff_map]
      by_cases hi : i < F.natDegree + 1
      · have hsum : FK.coeff i = kOf i := by
          dsimp only [FK]
          rw [finsetSum_coeff, Finset.sum_eq_single i]
          · rw [coeff_C_mul_X_pow]
            exact ite_eq_left rfl
          · intro j hj hji
            rw [coeff_C_mul_X_pow]
            exact ite_eq_right (Ne.symm hji)
          · intro hni
            exact (hni (Finset.mem_range.mpr hi)).elim
        rw [hsum, hkOf]
      · have hFi : F.coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i)
        have hFKi : FK.coeff i = 0 := by
          dsimp only [FK]
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hne : j ≠ i := by
            simp only [Finset.mem_range] at hj
            omega
          rw [coeff_C_mul_X_pow]
          exact ite_eq_right (Ne.symm hne)
        rw [hFKi, hFi, map_zero]
    have hFKsep : FK.Separable :=
      (separable_map (algebraMap K Ω)).mp (hFK ▸ hFsep)
    have haeval : aeval a FK = 0 := by
      apply (algebraMap L Ω).injective
      rw [map_zero, RingHom.algebraMap_toAlgebra τ.toRingHom,
        AlgHom.toRingHom_eq_coe τ, AlgHom.coe_toRingHom τ,
        ← aeval_algHom_apply τ a FK, aeval_def,
        ← eval_map (p := FK) (algebraMap K Ω) (τ a), hFK]
      have hτa : F.eval (τ a) = 0 := by
        have hma : (m.map (algebraMap K Ω)).eval (τ a) = 0 := by
          rw [eval_map_algebraMap, aeval_algHom_apply]
          simp [m]
        rw [← hFpow, eval_pow] at hma
        exact (pow_eq_zero_iff (expChar_pow_pos (R := Ω) p n).ne').mp hma
      simpa [aeval_def] using hτa
    exact Separable.of_dvd hFKsep (minpoly.dvd K a haeval)

end HodgeAtoms
