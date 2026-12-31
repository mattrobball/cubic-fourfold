module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic

public section

open Polynomial

namespace HodgeAtoms

universe u

/-- Stabilization isomorphism for the double extended Rees algebra: adjoining a polynomial
variable `y` to the first ideal (leaving the second fixed) replaces `B(I, J)` by the
polynomial ring `B(I, J)[Y]` with `Y = y / u` (fixing `u` and `v`). -/
noncomputable def doubleExtRees_adjoin_var_equiv {R : Type u} [CommRing R] (I J : Ideal R) :
    doubleExtRees (I.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
      (J.map Polynomial.C) ≃ₐ[R] Polynomial (doubleExtRees I J) := by
  classical
  let I' : Ideal (Polynomial R) := I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
  let J' : Ideal (Polynomial R) := J.map Polynomial.C
  have hmapC_coeff : ∀ {K : Ideal R} {c : Polynomial R},
      c ∈ K.map Polynomial.C → ∀ k : ℕ, c.coeff k ∈ K := by
    intro K c hc k
    rw [Ideal.mem_map_iff_exists_sum_mul_map] at hc
    obtain ⟨t, htK, cf, hsum⟩ := hc
    have hsum_coeff :
        (∑ i : t, cf i * Polynomial.C (i : R)).coeff k =
          ∑ i : t, (cf i * Polynomial.C (i : R)).coeff k := by
      simpa [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff R k)
          (fun i : t => cf i * Polynomial.C (i : R)) Finset.univ)
    rw [← hsum, hsum_coeff]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Polynomial.coeff_mul_C]
    exact Ideal.mul_mem_left K ((cf i).coeff k) (htK i.property)
  have hspanX_coeff0 : ∀ {b : Polynomial R},
      b ∈ Ideal.span {Polynomial.X} → b.coeff 0 = 0 := by
    intro b hb
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    exact Polynomial.coeff_X_mul_zero q
  have hI'_coeff0 : ∀ {y : Polynomial R},
      y ∈ I.map Polynomial.C ⊔ Ideal.span {Polynomial.X} → y.coeff 0 ∈ I := by
    intro y hy
    obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp hy
    rw [← hsum, Polynomial.coeff_add, hspanX_coeff0 hb, add_zero]
    exact hmapC_coeff ha 0
  have hcoeffI : ∀ (n : ℕ) {c : Polynomial R},
      c ∈ (I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ n →
      ∀ k : ℕ, c.coeff k ∈ I ^ (n - k) := by
    intro n
    induction n with
    | zero =>
        intro c hc k
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    | succ n ih =>
        intro c hc k
        rw [pow_succ] at hc
        refine Submodule.mul_induction_on hc ?_ ?_
        · intro x hx y hy
          rw [Polynomial.coeff_mul]
          refine Ideal.sum_mem _ fun ij hij => ?_
          have hsumk : ij.1 + ij.2 = k := by
            simpa using (Finset.mem_antidiagonal.mp hij)
          have hi_le : ij.1 ≤ k := by omega
          by_cases hik : ij.1 = k
          · have hj0 : ij.2 = 0 := by omega
            rw [hik, hj0]
            have hxcoeff : x.coeff k ∈ I ^ (n - k) := ih hx k
            have hy0 : y.coeff 0 ∈ I := hI'_coeff0 hy
            by_cases hk : k ≤ n
            · rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
              exact Ideal.mul_mem_mul hxcoeff hy0
            · have hzero : n + 1 - k = 0 := by omega
              rw [hzero, pow_zero, Ideal.one_eq_top]
              exact Submodule.mem_top
          · have hile : ij.1 < k := by omega
            have hxcoeff : x.coeff ij.1 ∈ I ^ (n - ij.1) := ih hx ij.1
            have hle : n + 1 - k ≤ n - ij.1 := by omega
            have hx' : x.coeff ij.1 ∈ I ^ (n + 1 - k) :=
              Ideal.pow_le_pow_right hle hxcoeff
            exact Ideal.mul_mem_right (y.coeff ij.2) (I ^ (n + 1 - k)) hx'
        · intro x y hx hy
          rw [Polynomial.coeff_add]
          exact add_mem hx hy
  have hJ'_coeff : ∀ (b : ℕ) {c : Polynomial R},
      c ∈ (J.map Polynomial.C) ^ b → ∀ k : ℕ, c.coeff k ∈ J ^ b := by
    intro b c hc k
    rw [← Ideal.map_pow] at hc
    exact hmapC_coeff hc k
  have htoNat_sub_nat : ∀ (a : ℤ) (i : ℕ), (a - (i : ℤ)).toNat = a.toNat - i := by
    intro a i
    by_cases h : 0 ≤ a - (i : ℤ)
    · have h1 : ((a - (i : ℤ)).toNat : ℤ) = a - (i : ℤ) := Int.toNat_of_nonneg h
      have ha : 0 ≤ a := by omega
      have h2 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      have hi : i ≤ a.toNat := by omega
      have h3 : ((a.toNat - i : ℕ) : ℤ) = (a.toNat : ℤ) - i := by
        rw [Nat.cast_sub hi]
      exact_mod_cast (by omega : ((a - (i : ℤ)).toNat : ℤ) = ((a.toNat - i : ℕ) : ℤ))
    · have h1 : (a - (i : ℤ)).toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge h)
      rw [h1]
      have hle : a.toNat ≤ i := by
        by_cases ha : 0 ≤ a
        · have h2 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
          omega
        · have h2 : a.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge ha)
          omega
      exact (Nat.sub_eq_zero_of_le hle).symm
  have htoNat_le_of_le : ∀ {a b : ℤ}, a ≤ b → a.toNat ≤ b.toNat := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have h2 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
      have hb : 0 ≤ b := le_trans ha hab
      have h3 : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
      omega
    · have ha0 : a.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge ha)
      rw [ha0]
      exact Nat.zero_le _
  have hcomb : ∀ (p : ℤ × ℤ) (c : Polynomial R),
      c ∈ (I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ p.1.toNat *
          (J.map Polynomial.C) ^ p.2.toNat →
      ∀ k : ℕ, c.coeff k ∈
        I ^ (((p - ((k : ℤ), (0 : ℤ))) : ℤ × ℤ).1).toNat *
          J ^ (((p - ((k : ℤ), (0 : ℤ))) : ℤ × ℤ).2).toNat := by
    intro p c hc k
    have hq1 : (((p - ((k : ℤ), (0 : ℤ))) : ℤ × ℤ).1).toNat =
        (p.1 - (k : ℤ)).toNat := by simp
    have hq2 : (((p - ((k : ℤ), (0 : ℤ))) : ℤ × ℤ).2).toNat = p.2.toNat := by simp
    rw [hq1, hq2]
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro x hx y hy
      rw [Polynomial.coeff_mul]
      refine Ideal.sum_mem _ fun ik hik => ?_
      have hsumk : ik.1 + ik.2 = k := by
        simpa using (Finset.mem_antidiagonal.mp hik)
      have hxcoeff : x.coeff ik.1 ∈ I ^ (p.1 - (ik.1 : ℤ)).toNat := by
        have hexp : (p.1 - (ik.1 : ℤ)).toNat = p.1.toNat - ik.1 :=
          htoNat_sub_nat p.1 ik.1
        rw [hexp]
        exact hcoeffI p.1.toNat hx ik.1
      have hycoeff : y.coeff ik.2 ∈ J ^ p.2.toNat := hJ'_coeff p.2.toNat hy ik.2
      have hk_le : ik.1 ≤ k := by omega
      have hle : (p.1 - (k : ℤ)).toNat ≤ (p.1 - (ik.1 : ℤ)).toNat :=
        htoNat_le_of_le (by omega)
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right hle hxcoeff) hycoeff
    · intro x y hx hy
      rw [Polynomial.coeff_add]
      exact add_mem hx hy
  have hmono_add_generic : ∀ {S : Type u} [CommRing S] (K L : Ideal S) (q : ℤ × ℤ)
      {a b : S} (ha : a ∈ K ^ q.1.toNat * L ^ q.2.toNat)
      (hb : b ∈ K ^ q.1.toNat * L ^ q.2.toNat),
      doubleExtRees.mono K L q (a + b) (add_mem ha hb) =
        doubleExtRees.mono K L q a ha + doubleExtRees.mono K L q b hb := by
    intro S _ K L q a b ha hb
    apply Subtype.ext
    rw [Subalgebra.coe_add, doubleExtRees.mono_val, doubleExtRees.mono_val,
      doubleExtRees.mono_val]
    exact AddMonoidAlgebra.single_add q a b
  have hmono_zero_generic : ∀ {S : Type u} [CommRing S] (K L : Ideal S) (q : ℤ × ℤ)
      (h : (0 : S) ∈ K ^ q.1.toNat * L ^ q.2.toNat),
      doubleExtRees.mono K L q 0 h = 0 := by
    intro S _ K L q h
    apply Subtype.ext
    rw [doubleExtRees.mono_val]
    simp
  have hmono_eq_generic : ∀ {S : Type u} [CommRing S] (K L : Ideal S)
      {q q' : ℤ × ℤ} {a a' : S} (hq : q = q') (ha : a = a')
      (h1 : a ∈ K ^ q.1.toNat * L ^ q.2.toNat)
      (h2 : a' ∈ K ^ q'.1.toNat * L ^ q'.2.toNat),
      doubleExtRees.mono K L q a h1 = doubleExtRees.mono K L q' a' h2 := by
    intro S _ K L q q' a a' hq ha h1 h2
    cases hq
    cases ha
    rfl
  have hdecomp_generic : ∀ {S : Type u} [CommRing S] (K L : Ideal S)
      (f : doubleExtRees K L),
      (∑ p ∈ f.1.coeff.support,
        doubleExtRees.mono K L p (f.1.coeff p) (doubleExtRees.coeff_mem K L f p)) = f := by
    intro S _ K L f
    apply Subtype.ext
    change ((Subalgebra.val (doubleExtRees K L)) (∑ p ∈ f.1.coeff.support,
        doubleExtRees.mono K L p (f.1.coeff p) (doubleExtRees.coeff_mem K L f p))) = f.1
    rw [map_sum]
    have hterm : ∀ p ∈ f.1.coeff.support,
        ((Subalgebra.val (doubleExtRees K L))
          (doubleExtRees.mono K L p (f.1.coeff p)
            (doubleExtRees.coeff_mem K L f p))) =
          AddMonoidAlgebra.single p (f.1.coeff p) := by
      intro p hp
      exact doubleExtRees.mono_val K L p (f.1.coeff p) _
    rw [Finset.sum_congr rfl hterm]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro q
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hq : q ∈ f.1.coeff.support
    · rw [Finset.sum_eq_single q]
      · simp
      · intro p hp hpq
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hpq]
      · intro hqnot
        exact absurd hq hqnot
    · rw [Finset.sum_eq_zero]
      · have hzero : f.1.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
        simpa using hzero.symm
      · intro p hp
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hpq]
  let baseFull : AddMonoidAlgebra R (ℤ × ℤ) →ₐ[R]
      AddMonoidAlgebra (Polynomial R) (ℤ × ℤ) :=
    AddMonoidAlgebra.mapAlgHom (ℤ × ℤ) (Polynomial.CAlgHom (R := R) (A := R))
  have hbase_coeff : ∀ (f : AddMonoidAlgebra R (ℤ × ℤ)) (p : ℤ × ℤ),
      (baseFull f).coeff p = Polynomial.C (f.coeff p) := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero =>
        intro p
        simp
    | add x y hx hy =>
        intro p
        simp [map_add, hx, hy]
    | single m a =>
        intro p
        change (AddMonoidAlgebra.mapAlgHom (ℤ × ℤ)
          (Polynomial.CAlgHom (R := R) (A := R))
            (AddMonoidAlgebra.single m a)).coeff p = _
        rw [AddMonoidAlgebra.mapAlgHom_single]
        by_cases hpm : p = m
        · subst hpm
          simp
        · simp [hpm]
  have hC_mem : ∀ (q : ℤ × ℤ) {a : R},
      a ∈ I ^ q.1.toNat * J ^ q.2.toNat →
      Polynomial.C a ∈ I' ^ q.1.toNat * J' ^ q.2.toNat := by
    intro q a ha
    have hmap := Ideal.mem_map_of_mem Polynomial.C ha
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hmap
    have hIle : (I.map Polynomial.C) ^ q.1.toNat ≤ I' ^ q.1.toNat :=
      Ideal.pow_right_mono le_sup_left _
    exact Ideal.mul_mono_left hIle hmap
  have hbase_mem : ∀ f : doubleExtRees I J,
      baseFull f.1 ∈ doubleExtRees I' J' := by
    intro f
    rw [doubleExtRees.mem_iff I' J']
    intro p
    rw [hbase_coeff]
    exact hC_mem p (doubleExtRees.coeff_mem I J f p)
  let baseLin : doubleExtRees I J →ₗ[R] doubleExtRees I' J' :=
    { toFun := fun f => ⟨baseFull f.1, hbase_mem f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        show baseFull (f + g).1 = baseFull f.1 + baseFull g.1
        rw [Subalgebra.coe_add]
        exact map_add baseFull f.1 g.1
      map_smul' := by
        intro r f
        apply Subtype.ext
        show baseFull (r • f).1 = r • baseFull f.1
        rw [Subalgebra.coe_smul]
        exact map_smul baseFull r f.1 }
  let base : doubleExtRees I J →ₐ[R] doubleExtRees I' J' :=
    AlgHom.ofLinearMap baseLin
      (by
        apply Subtype.ext
        change baseFull (1 : AddMonoidAlgebra R (ℤ × ℤ)) = 1
        exact map_one baseFull)
      (by
        intro f g
        apply Subtype.ext
        change baseFull (f * g).1 = baseFull f.1 * baseFull g.1
        rw [Subalgebra.coe_mul]
        exact map_mul baseFull f.1 g.1)
  have hbase_coeff_sub : ∀ (f : doubleExtRees I J) (p : ℤ × ℤ),
      ((base f).1).coeff p = Polynomial.C (f.1.coeff p) := by
    intro f p
    change (baseFull f.1).coeff p = _
    exact hbase_coeff f.1 p
  have hy_mem : Polynomial.X ∈ I' ^ ((1 : ℤ).toNat) * J' ^ ((0 : ℤ).toNat) := by
    have hX : Polynomial.X ∈ I' :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self Polynomial.X)
    have h1n : ((1 : ℤ).toNat) = 1 := by norm_num
    have h0n : ((0 : ℤ).toNat) = 0 := by norm_num
    rw [h1n, h0n, pow_one, pow_zero]
    have hone : (1 : Polynomial R) ∈ (1 : Ideal (Polynomial R)) := by
      rw [Ideal.one_eq_top]
      exact Submodule.mem_top
    simpa using Ideal.mul_mem_mul hX hone
  let y : doubleExtRees I' J' :=
    doubleExtRees.mono I' J' ((1 : ℤ), (0 : ℤ)) Polynomial.X hy_mem
  let ψRing : Polynomial (doubleExtRees I J) →+* doubleExtRees I' J' :=
    Polynomial.eval₂RingHom base.toRingHom y
  let ψ : Polynomial (doubleExtRees I J) →ₐ[R] doubleExtRees I' J' :=
    { toFun := ψRing
      map_one' := ψRing.map_one
      map_mul' := ψRing.map_mul
      map_zero' := ψRing.map_zero
      map_add' := ψRing.map_add
      commutes' := by
        intro r
        change Polynomial.eval₂ base.toRingHom y
          (algebraMap R (Polynomial (doubleExtRees I J)) r) =
            algebraMap R (doubleExtRees I' J') r
        have hC : algebraMap R (Polynomial (doubleExtRees I J)) r =
            Polynomial.C (algebraMap R (doubleExtRees I J) r) := rfl
        rw [hC, Polynomial.eval₂_C]
        exact base.commutes r }
  let T : (p : ℤ × ℤ) → (c : Polynomial R) →
      c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat →
        Polynomial (doubleExtRees I J) :=
    fun p c hc => ∑ k ∈ c.support,
      Polynomial.monomial k
        (doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
          (hcomb p c hc k))
  let φ : doubleExtRees I' J' → Polynomial (doubleExtRees I J) :=
    fun f => ∑ p ∈ f.1.coeff.support, T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)
  have hT_coeff : ∀ (p : ℤ × ℤ) (c : Polynomial R)
      (hc : c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat) (k : ℕ),
      (T p c hc).coeff k =
        doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
          (hcomb p c hc k) := by
    intro p c hc k
    classical
    dsimp only [T]
    have hcoeffsum :
        (∑ j ∈ c.support,
          Polynomial.monomial j
            (doubleExtRees.mono I J (p - ((j : ℤ), (0 : ℤ))) (c.coeff j)
              (hcomb p c hc j))).coeff k =
        ∑ j ∈ c.support,
          (Polynomial.monomial j
            (doubleExtRees.mono I J (p - ((j : ℤ), (0 : ℤ))) (c.coeff j)
              (hcomb p c hc j))).coeff k := by
      simpa [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff (doubleExtRees I J) k)
          (fun j => Polynomial.monomial j
            (doubleExtRees.mono I J (p - ((j : ℤ), (0 : ℤ))) (c.coeff j)
              (hcomb p c hc j))) c.support)
    rw [hcoeffsum]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_monomial]
    · intro j hj hjk
      rw [Polynomial.coeff_monomial]
      simp [hjk]
    · intro hk
      have hz : c.coeff k = 0 := by
        have := Finsupp.notMem_support_iff.mp hk
        simpa using this
      rw [Polynomial.coeff_monomial]
      simp [hz]
      exact hmono_zero_generic I J (p - ((k : ℤ), (0 : ℤ))) _
  have hT_irrel : ∀ (p : ℤ × ℤ) (c : Polynomial R)
      (h1 h2 : c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat),
      T p c h1 = T p c h2 := by
    intro p c h1 h2
    apply Polynomial.ext
    intro k
    calc
      (T p c h1).coeff k =
          doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
            (hcomb p c h1 k) := hT_coeff p c h1 k
      _ = doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
            (hcomb p c h2 k) := rfl
      _ = (T p c h2).coeff k := (hT_coeff p c h2 k).symm
  have hT_congr : ∀ (p : ℤ × ℤ) {c d : Polynomial R}
      (hcd : c = d)
      (hc : c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat)
      (hd : d ∈ I' ^ p.1.toNat * J' ^ p.2.toNat),
      T p c hc = T p d hd := by
    intro p c d hcd hc hd
    subst hcd
    exact hT_irrel p c hc hd
  have hT_zero : ∀ (p : ℤ × ℤ)
      (hc : (0 : Polynomial R) ∈ I' ^ p.1.toNat * J' ^ p.2.toNat),
      T p 0 hc = 0 := by
    intro p hc
    dsimp only [T]
    simp
  have hT_add : ∀ (p : ℤ × ℤ) (c d : Polynomial R)
      (hc : c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat)
      (hd : d ∈ I' ^ p.1.toNat * J' ^ p.2.toNat),
      T p (c + d) (add_mem hc hd) = T p c hc + T p d hd := by
    intro p c d hc hd
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_add]
    calc
      (T p (c + d) (add_mem hc hd)).coeff k =
          doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) ((c + d).coeff k)
            (hcomb p (c + d) (add_mem hc hd) k) :=
        hT_coeff p (c + d) (add_mem hc hd) k
      _ = doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ)))
            (c.coeff k + d.coeff k)
            (add_mem (hcomb p c hc k) (hcomb p d hd k)) :=
        hmono_eq_generic I J rfl (Polynomial.coeff_add c d k) _ _
      _ = doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
            (hcomb p c hc k) +
          doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (d.coeff k)
            (hcomb p d hd k) :=
        hmono_add_generic I J _ (hcomb p c hc k) (hcomb p d hd k)
      _ = (T p c hc).coeff k + (T p d hd).coeff k := by
        rw [hT_coeff p c hc k, hT_coeff p d hd k]
  have hφ_coeff : ∀ (f : doubleExtRees I' J') (k : ℕ),
      (φ f).coeff k =
        ∑ p ∈ f.1.coeff.support,
          doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ)))
            ((f.1.coeff p).coeff k) (hcomb p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p) k) := by
    intro f k
    dsimp only [φ]
    have hcoeffsum :
        (∑ p ∈ f.1.coeff.support, T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)).coeff k =
          ∑ p ∈ f.1.coeff.support,
            (T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)).coeff k := by
      simpa [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff (doubleExtRees I J) k)
          (fun p => T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)) f.1.coeff.support)
    rw [hcoeffsum]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact hT_coeff p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p) k
  have hφ_add : ∀ f g : doubleExtRees I' J', φ (f + g) = φ f + φ g := by
    intro f g
    let U : Finset (ℤ × ℤ) := f.1.coeff.support ∪ g.1.coeff.support
    have hfg_apply : ∀ p, (f + g).1.coeff p = f.1.coeff p + g.1.coeff p := by
      intro p
      rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hsub : (f + g).1.coeff.support ⊆ U := by
      intro p hp
      have hp' : (f + g).1.coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
      by_contra hmem
      have hmem' : p ∉ f.1.coeff.support ∧ p ∉ g.1.coeff.support := by
        simpa [U, Finset.mem_union] using hmem
      have hf0 : f.1.coeff p = 0 := Finsupp.notMem_support_iff.mp hmem'.1
      have hg0 : g.1.coeff p = 0 := Finsupp.notMem_support_iff.mp hmem'.2
      apply hp'
      rw [hfg_apply p, hf0, hg0, add_zero]
    have h1 : φ (f + g) = ∑ p ∈ U, T p ((f + g).1.coeff p) (doubleExtRees.coeff_mem I' J' (f + g) p) := by
      dsimp only [φ]
      exact Finset.sum_subset hsub (fun p hpU hpNot => by
        have hzero : (f + g).1.coeff p = 0 := Finsupp.notMem_support_iff.mp hpNot
        have hc := doubleExtRees.coeff_mem I' J' (f + g) p
        have hzeroMem : (0 : Polynomial R) ∈ I' ^ p.1.toNat * J' ^ p.2.toNat := zero_mem _
        exact (hT_congr p hzero hc hzeroMem).trans (hT_zero p hzeroMem))
    have h2 : (∑ p ∈ U, T p ((f + g).1.coeff p) (doubleExtRees.coeff_mem I' J' (f + g) p)) =
        ∑ p ∈ U, T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p) +
          ∑ p ∈ U, T p (g.1.coeff p) (doubleExtRees.coeff_mem I' J' g p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hpU => ?_
      have hmemAdd : f.1.coeff p + g.1.coeff p ∈ I' ^ p.1.toNat * J' ^ p.2.toNat :=
        add_mem (doubleExtRees.coeff_mem I' J' f p) (doubleExtRees.coeff_mem I' J' g p)
      have hmemFG : (f + g).1.coeff p ∈ I' ^ p.1.toNat * J' ^ p.2.toNat :=
        doubleExtRees.coeff_mem I' J' (f + g) p
      rw [hT_congr p (hfg_apply p) hmemFG hmemAdd]
      exact hT_add p (f.1.coeff p) (g.1.coeff p) (doubleExtRees.coeff_mem I' J' f p) (doubleExtRees.coeff_mem I' J' g p)
    have h3f : (∑ p ∈ U, T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)) = φ f := by
      symm
      dsimp only [φ]
      exact Finset.sum_subset (Finset.subset_union_left) (fun p hpU hpNot => by
        have hzero : f.1.coeff p = 0 := Finsupp.notMem_support_iff.mp hpNot
        have hc := doubleExtRees.coeff_mem I' J' f p
        have hzeroMem : (0 : Polynomial R) ∈ I' ^ p.1.toNat * J' ^ p.2.toNat := zero_mem _
        exact (hT_congr p hzero hc hzeroMem).trans (hT_zero p hzeroMem))
    have h3g : (∑ p ∈ U, T p (g.1.coeff p) (doubleExtRees.coeff_mem I' J' g p)) = φ g := by
      symm
      dsimp only [φ]
      exact Finset.sum_subset (Finset.subset_union_right) (fun p hpU hpNot => by
        have hzero : g.1.coeff p = 0 := Finsupp.notMem_support_iff.mp hpNot
        have hc := doubleExtRees.coeff_mem I' J' g p
        have hzeroMem : (0 : Polynomial R) ∈ I' ^ p.1.toNat * J' ^ p.2.toNat := zero_mem _
        exact (hT_congr p hzero hc hzeroMem).trans (hT_zero p hzeroMem))
    rw [h1, h2, h3f, h3g]
  have hφ_base : ∀ a : doubleExtRees I J, φ (base a) = Polynomial.C a := by
    intro a
    have hsupp_base : (base a).1.coeff.support = a.1.coeff.support := by
      apply Finset.ext
      intro p
      simp only [Finsupp.mem_support_iff]
      have hbc : ((base a).1).coeff p = Polynomial.C (a.1.coeff p) :=
        hbase_coeff_sub a p
      rw [show (base a).1.coeff p = ((base a).1).coeff p from rfl, hbc]
      constructor
      · intro h h0
        apply h
        rw [h0]
        simp
      · intro h hC
        apply h
        have hco := congrArg (fun q : Polynomial R => q.coeff 0) hC
        simpa using hco
    have hinner : ∀ p (hp : p ∈ a.1.coeff.support),
        T p ((base a).1.coeff p) (doubleExtRees.coeff_mem I' J' (base a) p) =
          Polynomial.C (doubleExtRees.mono I J p (a.1.coeff p) (doubleExtRees.coeff_mem I J a p)) := by
      intro p hp
      have hne : a.1.coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
      have hbasep : (base a).1.coeff p = Polynomial.C (a.1.coeff p) := by
        simpa using hbase_coeff_sub a p
      have hcmem : Polynomial.C (a.1.coeff p) ∈ I' ^ p.1.toNat * J' ^ p.2.toNat :=
        hC_mem p (doubleExtRees.coeff_mem I J a p)
      rw [hT_congr p hbasep (doubleExtRees.coeff_mem I' J' (base a) p) hcmem]
      dsimp only [T]
      rw [Polynomial.support_C hne, Finset.sum_singleton]
      have hcoeff0 : (Polynomial.C (a.1.coeff p)).coeff 0 = a.1.coeff p := by simp
      have hp0 : p - (((0 : ℕ) : ℤ), (0 : ℤ)) = p := by ext <;> simp
      have hmono_eq :
          doubleExtRees.mono I J (p - (((0 : ℕ) : ℤ), (0 : ℤ)))
            ((Polynomial.C (a.1.coeff p)).coeff 0)
            (hcomb p (Polynomial.C (a.1.coeff p)) hcmem 0) =
          doubleExtRees.mono I J p (a.1.coeff p)
            (doubleExtRees.coeff_mem I J a p) :=
        hmono_eq_generic I J hp0 hcoeff0 _ _
      calc
        Polynomial.monomial 0 (doubleExtRees.mono I J (p - (((0 : ℕ) : ℤ), (0 : ℤ)))
            ((Polynomial.C (a.1.coeff p)).coeff 0)
            (hcomb p (Polynomial.C (a.1.coeff p)) hcmem 0)) =
            Polynomial.C (doubleExtRees.mono I J (p - (((0 : ℕ) : ℤ), (0 : ℤ)))
              ((Polynomial.C (a.1.coeff p)).coeff 0)
              (hcomb p (Polynomial.C (a.1.coeff p)) hcmem 0)) := by
          simpa using (Polynomial.C_mul_X_pow_eq_monomial
            (R := doubleExtRees I J) (a := doubleExtRees.mono I J
              (p - (((0 : ℕ) : ℤ), (0 : ℤ)))
              ((Polynomial.C (a.1.coeff p)).coeff 0)
              (hcomb p (Polynomial.C (a.1.coeff p)) hcmem 0)) (n := 0)).symm
        _ = Polynomial.C (doubleExtRees.mono I J p (a.1.coeff p)
              (doubleExtRees.coeff_mem I J a p)) := by
          rw [hmono_eq]
    have hsum_mono : (∑ p ∈ a.1.coeff.support,
        doubleExtRees.mono I J p (a.1.coeff p) (doubleExtRees.coeff_mem I J a p)) = a := by
      apply Subtype.ext
      change ((Subalgebra.val (doubleExtRees I J)) (∑ p ∈ a.1.coeff.support,
        doubleExtRees.mono I J p (a.1.coeff p) (doubleExtRees.coeff_mem I J a p))) =
          ((Subalgebra.val (doubleExtRees I J)) a)
      rw [map_sum]
      have hterm : ∀ p ∈ a.1.coeff.support,
          ((Subalgebra.val (doubleExtRees I J))
            (doubleExtRees.mono I J p (a.1.coeff p)
              (doubleExtRees.coeff_mem I J a p))) =
            AddMonoidAlgebra.single p (a.1.coeff p) := by
        intro p hp
        exact doubleExtRees.mono_val I J p (a.1.coeff p) _
      rw [Finset.sum_congr rfl hterm]
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro q
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hq : q ∈ a.1.coeff.support
      · rw [Finset.sum_eq_single q]
        · simp
        · intro p hp hpq
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hpq]
        · intro hqnot
          exact absurd hq hqnot
      · rw [Finset.sum_eq_zero]
        · have hzero : a.1.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
          simpa using hzero.symm
        · intro p hp
          have hpq : p ≠ q := fun h => hq (h ▸ hp)
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hpq]
    dsimp only [φ]
    rw [hsupp_base]
    rw [show (∑ p ∈ a.1.coeff.support, T p ((base a).1.coeff p) ((doubleExtRees.coeff_mem I' J' (base a) p))) =
        ∑ p ∈ a.1.coeff.support,
          Polynomial.C (doubleExtRees.mono I J p (a.1.coeff p) (doubleExtRees.coeff_mem I J a p)) from
      Finset.sum_congr rfl hinner]
    rw [← map_sum (Polynomial.C : doubleExtRees I J →+* Polynomial (doubleExtRees I J))
      (fun p => doubleExtRees.mono I J p (a.1.coeff p) (doubleExtRees.coeff_mem I J a p)) a.1.coeff.support]
    rw [hsum_mono]
  have hX_cancel : ∀ c : Polynomial R, c * Polynomial.X = 0 → c = 0 := by
    intro c hc
    apply Polynomial.ext
    intro n
    have h1 := congrArg (fun p : Polynomial R => p.coeff (n + 1)) hc
    simpa [Polynomial.coeff_mul_X] using h1
  have hfy_coeff : ∀ (f : doubleExtRees I' J') (p : ℤ × ℤ),
      ((f * y).1).coeff p = (f.1).coeff (p + (-((1 : ℤ), (0 : ℤ)))) * Polynomial.X := by
    intro f p
    have hval : (f * y).1 =
        f.1 * AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) Polynomial.X := by
      rw [Subalgebra.coe_mul]
      change f.1 * y.1 = _
      congr 1
      exact doubleExtRees.mono_val I' J' ((1 : ℤ), (0 : ℤ)) Polynomial.X hy_mem
    rw [hval]
    exact AddMonoidAlgebra.coeff_mul_single_apply f.1 Polynomial.X ((1 : ℤ), (0 : ℤ)) p
  have hsupp_my : ∀ f : doubleExtRees I' J',
      (f * y).1.coeff.support =
        f.1.coeff.support.image (fun q : ℤ × ℤ => q + ((1 : ℤ), (0 : ℤ))) := by
    intro f
    apply Finset.ext
    intro p
    rw [Finset.mem_image, Finsupp.mem_support_iff]
    constructor
    · intro hp
      have hpcoeff := hfy_coeff f p
      have hne : (f.1).coeff (p + (-((1 : ℤ), (0 : ℤ)))) ≠ 0 := by
        intro h0
        apply hp
        rw [hpcoeff, h0, zero_mul]
      refine ⟨p + (-((1 : ℤ), (0 : ℤ))), ?_, ?_⟩
      · rw [Finsupp.mem_support_iff]
        exact hne
      · ext <;> simp
    · rintro ⟨q, hq, rfl⟩
      rw [hfy_coeff]
      have hq' : (f.1).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have harg : (q + ((1 : ℤ), (0 : ℤ))) + (-((1 : ℤ), (0 : ℤ))) = q := by ext <;> simp
      rw [harg]
      intro hzero
      apply hq'
      apply hX_cancel
      simpa using hzero
  have hT_mul_X : ∀ (q : ℤ × ℤ) (c : Polynomial R)
      (hc : c ∈ I' ^ q.1.toNat * J' ^ q.2.toNat)
      (hc' : c * Polynomial.X ∈
        I' ^ (q + ((1 : ℤ), (0 : ℤ))).1.toNat *
          J' ^ (q + ((1 : ℤ), (0 : ℤ))).2.toNat),
      T (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc' =
        T q c hc * Polynomial.X := by
    intro q c hc hc'
    apply Polynomial.ext
    intro k
    cases k with
    | zero =>
        calc
          (T (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc').coeff 0 =
              doubleExtRees.mono I J
                ((q + ((1 : ℤ), (0 : ℤ))) - (((0 : ℕ) : ℤ), (0 : ℤ)))
                ((c * Polynomial.X).coeff 0)
                (hcomb (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc' 0) :=
            hT_coeff (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc' 0
          _ = doubleExtRees.mono I J
                ((q + ((1 : ℤ), (0 : ℤ))) - (((0 : ℕ) : ℤ), (0 : ℤ)))
                (0 : R) (zero_mem _) :=
            hmono_eq_generic I J rfl (Polynomial.coeff_mul_X_zero c) _ _
          _ = 0 := hmono_zero_generic I J _ _
          _ = ((T q c hc) * Polynomial.X).coeff 0 := by
            rw [Polynomial.coeff_mul_X_zero]
        rfl
    | succ j =>
        have hexp : (q + ((1 : ℤ), (0 : ℤ))) - (((j + 1 : ℕ) : ℤ), (0 : ℤ)) =
            q - ((j : ℤ), (0 : ℤ)) := by
          ext <;> simp [Nat.cast_add]
        calc
          (T (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc').coeff (j + 1) =
              doubleExtRees.mono I J
                ((q + ((1 : ℤ), (0 : ℤ))) - (((j + 1 : ℕ) : ℤ), (0 : ℤ)))
                ((c * Polynomial.X).coeff (j + 1))
                (hcomb (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc' (j + 1)) :=
            hT_coeff (q + ((1 : ℤ), (0 : ℤ))) (c * Polynomial.X) hc' (j + 1)
          _ = doubleExtRees.mono I J (q - ((j : ℤ), (0 : ℤ)))
                (c.coeff j) (hcomb q c hc j) :=
            hmono_eq_generic I J hexp (Polynomial.coeff_mul_X c j) _ _
          _ = (T q c hc).coeff j := (hT_coeff q c hc j).symm
          _ = ((T q c hc) * Polynomial.X).coeff (j + 1) := by
            rw [Polynomial.coeff_mul_X]
        rfl
  have hmono_sum_generic : ∀ {S : Type u} [CommRing S] (K L : Ideal S) (q : ℤ × ℤ)
      {ι : Type} (s : Finset ι) (a : ι → S)
      (ha : ∀ i, a i ∈ K ^ q.1.toNat * L ^ q.2.toNat)
      (hsum : (∑ i ∈ s, a i) ∈ K ^ q.1.toNat * L ^ q.2.toNat),
      (∑ i ∈ s, doubleExtRees.mono K L q (a i) (ha i)) =
        doubleExtRees.mono K L q (∑ i ∈ s, a i) hsum := by
    intro S _ K L q ι s a ha hsum
    apply Subtype.ext
    change ((Subalgebra.val (doubleExtRees K L))
      (∑ i ∈ s, doubleExtRees.mono K L q (a i) (ha i))) =
        (doubleExtRees.mono K L q (∑ i ∈ s, a i) hsum).1
    rw [map_sum, doubleExtRees.mono_val]
    have hterm : ∀ i ∈ s,
        ((Subalgebra.val (doubleExtRees K L))
          (doubleExtRees.mono K L q (a i) (ha i))) =
          AddMonoidAlgebra.single q (a i) := by
      intro i hi
      exact doubleExtRees.mono_val K L q (a i) (ha i)
    rw [Finset.sum_congr rfl hterm]
    rw [← AddMonoidAlgebra.singleAddHom_apply, map_sum]
    rfl
  have hφ_mul_y : ∀ f : doubleExtRees I' J',
      φ (f * y) = φ f * Polynomial.X := by
    intro f
    dsimp only [φ]
    rw [hsupp_my f]
    rw [Finset.sum_image (fun x hx y hy hxy => by
      have h := congrArg (fun z : ℤ × ℤ => z + (-((1 : ℤ), (0 : ℤ)))) hxy
      simpa using h)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hcoeff : ((f * y).1).coeff (q + ((1 : ℤ), (0 : ℤ))) =
        (f.1).coeff q * Polynomial.X := by
      rw [hfy_coeff f (q + ((1 : ℤ), (0 : ℤ)))]
      have harg : (q + ((1 : ℤ), (0 : ℤ))) + (-((1 : ℤ), (0 : ℤ))) = q := by ext <;> simp
      rw [harg]
    have hmem_my : ((f * y).1).coeff (q + ((1 : ℤ), (0 : ℤ))) ∈
        I' ^ (q + ((1 : ℤ), (0 : ℤ))).1.toNat *
          J' ^ (q + ((1 : ℤ), (0 : ℤ))).2.toNat :=
      (doubleExtRees.coeff_mem I' J' (f * y) (q + ((1 : ℤ), (0 : ℤ))))
    have hmem_cX : (f.1).coeff q * Polynomial.X ∈
        I' ^ (q + ((1 : ℤ), (0 : ℤ))).1.toNat *
          J' ^ (q + ((1 : ℤ), (0 : ℤ))).2.toNat := by
      rw [← hcoeff]
      exact hmem_my
    rw [hT_congr (q + ((1 : ℤ), (0 : ℤ))) hcoeff hmem_my hmem_cX]
    rw [hT_mul_X q ((f.1).coeff q) (doubleExtRees.coeff_mem I' J' f q) hmem_cX]
  have hXpow_mem : ∀ k : ℕ,
      Polynomial.X ^ k ∈
        I' ^ ((((k : ℤ), (0 : ℤ)) : ℤ × ℤ).1.toNat) *
          J' ^ ((((k : ℤ), (0 : ℤ)) : ℤ × ℤ).2.toNat) := by
    intro k
    have h1 : ((((k : ℤ), (0 : ℤ)) : ℤ × ℤ).1.toNat) = k := by simp
    have h2 : ((((k : ℤ), (0 : ℤ)) : ℤ × ℤ).2.toNat) = 0 := by simp
    rw [h1, h2]
    have hX : Polynomial.X ∈ I' :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self Polynomial.X)
    have hXk : ∀ n : ℕ, Polynomial.X ^ n ∈ I' ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ]
          exact Ideal.mul_mem_mul ih hX
    have hone : (1 : Polynomial R) ∈ J' ^ 0 := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    simpa using Ideal.mul_mem_mul (hXk k) hone
  have hy_pow : ∀ k : ℕ,
      y ^ k = doubleExtRees.mono I' J' (((k : ℤ), (0 : ℤ)))
        (Polynomial.X ^ k) (hXpow_mem k) := by
    intro k
    induction k with
    | zero =>
        apply Subtype.ext
        rw [pow_zero, doubleExtRees.mono_val]
        change (AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : Polynomial R) :
            AddMonoidAlgebra (Polynomial R) (ℤ × ℤ)) =
          AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (Polynomial.X ^ 0)
        simp
    | succ k ih =>
        rw [pow_succ, ih]
        dsimp only [y]
        rw [doubleExtRees.mono_mul]
        have hp : ((k : ℤ), (0 : ℤ)) + ((1 : ℤ), (0 : ℤ)) =
            ((((k + 1 : ℕ) : ℤ)), (0 : ℤ)) := by
          ext <;> simp [Nat.cast_add]
        have hc : (Polynomial.X : Polynomial R) ^ k * Polynomial.X =
            Polynomial.X ^ (k + 1) := by
          rw [pow_succ]
        exact hmono_eq_generic I' J'
          (q := ((k : ℤ), (0 : ℤ)) + ((1 : ℤ), (0 : ℤ)))
          (q' := ((((k + 1 : ℕ) : ℤ)), (0 : ℤ)))
          (a := Polynomial.X ^ k * Polynomial.X)
          (a' := Polynomial.X ^ (k + 1))
          hp hc (doubleExtRees.mono_mem_mul I' J' (hXpow_mem k) hy_mem)
          (hXpow_mem (k + 1))
  have hbase_mono : ∀ (q : ℤ × ℤ) {a : R}
      (ha : a ∈ I ^ q.1.toNat * J ^ q.2.toNat),
      base (doubleExtRees.mono I J q a ha) =
        doubleExtRees.mono I' J' q (Polynomial.C a) (hC_mem q ha) := by
    intro q a ha
    apply Subtype.ext
    change (baseFull (doubleExtRees.mono I J q a ha).1) =
      (doubleExtRees.mono I' J' q (Polynomial.C a) (hC_mem q ha)).1
    rw [doubleExtRees.mono_val, doubleExtRees.mono_val]
    dsimp only [baseFull]
    rw [AddMonoidAlgebra.mapAlgHom_single]
    rfl
  have hT_psi : ∀ (p : ℤ × ℤ) (c : Polynomial R)
      (hc : c ∈ I' ^ p.1.toNat * J' ^ p.2.toNat),
      ψ (T p c hc) = doubleExtRees.mono I' J' p c hc := by
    intro p c hc
    dsimp only [T]
    rw [map_sum]
    have hmem_term : ∀ k ∈ c.support,
        Polynomial.C (c.coeff k) * Polynomial.X ^ k ∈
          I' ^ p.1.toNat * J' ^ p.2.toNat := by
      intro k hk
      have h1 : Polynomial.C (c.coeff k) ∈
          I' ^ (p - ((k : ℤ), (0 : ℤ))).1.toNat *
            J' ^ (p - ((k : ℤ), (0 : ℤ))).2.toNat :=
        hC_mem _ (hcomb p c hc k)
      have h2 : Polynomial.X ^ k ∈
          I' ^ (((k : ℤ), (0 : ℤ)) : ℤ × ℤ).1.toNat *
            J' ^ (((k : ℤ), (0 : ℤ)) : ℤ × ℤ).2.toNat :=
        hXpow_mem k
      have hp : (p - ((k : ℤ), (0 : ℤ))) + ((k : ℤ), (0 : ℤ)) = p := by
        ext <;> simp
      rw [← hp]
      exact doubleExtRees.mono_mem_mul I' J' h1 h2
    have hmem_all : ∀ k : ℕ,
        Polynomial.C (c.coeff k) * Polynomial.X ^ k ∈
          I' ^ p.1.toNat * J' ^ p.2.toNat := by
      intro k
      by_cases hk : k ∈ c.support
      · exact hmem_term k hk
      · have hz : c.coeff k = 0 := by
          have := Finsupp.notMem_support_iff.mp hk
          simpa using this
        have hzero : Polynomial.C (c.coeff k) * Polynomial.X ^ k = 0 := by
          rw [hz]
          simp
        rw [hzero]
        exact zero_mem _
    have hterm : ∀ (k : ℕ) (hk : k ∈ c.support),
        ψ (Polynomial.monomial k
          (doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
            (hcomb p c hc k))) =
        doubleExtRees.mono I' J' p
          (Polynomial.C (c.coeff k) * Polynomial.X ^ k) (hmem_all k) := by
      intro k hk
      change Polynomial.eval₂ base.toRingHom y (Polynomial.monomial k
        (doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
          (hcomb p c hc k))) = _
      rw [Polynomial.eval₂_monomial]
      change base (doubleExtRees.mono I J (p - ((k : ℤ), (0 : ℤ))) (c.coeff k)
          (hcomb p c hc k)) * y ^ k = _
      rw [hbase_mono (p - ((k : ℤ), (0 : ℤ))) (hcomb p c hc k), hy_pow k]
      rw [doubleExtRees.mono_mul]
      have hp : (p - ((k : ℤ), (0 : ℤ))) + ((k : ℤ), (0 : ℤ)) = p := by
        ext <;> simp
      have h1 : Polynomial.C (c.coeff k) ∈
          I' ^ (p - ((k : ℤ), (0 : ℤ))).1.toNat *
            J' ^ (p - ((k : ℤ), (0 : ℤ))).2.toNat :=
        hC_mem _ (hcomb p c hc k)
      have h2 : Polynomial.X ^ k ∈
          I' ^ (((k : ℤ), (0 : ℤ)) : ℤ × ℤ).1.toNat *
            J' ^ (((k : ℤ), (0 : ℤ)) : ℤ × ℤ).2.toNat :=
        hXpow_mem k
      exact hmono_eq_generic I' J' hp rfl
        (doubleExtRees.mono_mem_mul I' J' h1 h2) (hmem_all k)
    rw [Finset.sum_congr rfl (fun k hk => hterm k hk)]
    have hpoly : (∑ k ∈ c.support,
        Polynomial.C (c.coeff k) * Polynomial.X ^ k) = c := by
      have h := Polynomial.sum_C_mul_X_pow_eq c
      rw [Polynomial.sum_def] at h
      exact h
    have hsum_mem : (∑ k ∈ c.support,
        Polynomial.C (c.coeff k) * Polynomial.X ^ k) ∈
          I' ^ p.1.toNat * J' ^ p.2.toNat := by
      rw [hpoly]
      exact hc
    rw [hmono_sum_generic I' J' p c.support
      (fun k => Polynomial.C (c.coeff k) * Polynomial.X ^ k) hmem_all hsum_mem]
    exact hmono_eq_generic I' J' rfl hpoly hsum_mem hc
  have hψφ : ∀ f : doubleExtRees I' J', ψ (φ f) = f := by
    intro f
    dsimp only [φ]
    rw [map_sum]
    have hcongr : (∑ p ∈ f.1.coeff.support, ψ (T p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p))) =
        ∑ p ∈ f.1.coeff.support,
          doubleExtRees.mono I' J' p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p) :=
      Finset.sum_congr rfl fun p hp => hT_psi p (f.1.coeff p) (doubleExtRees.coeff_mem I' J' f p)
    rw [hcongr, hdecomp_generic I' J' f]
  have hφψ : ∀ q : Polynomial (doubleExtRees I J), φ (ψ q) = q := by
    have hCψ : ∀ a : doubleExtRees I J, ψ (Polynomial.C a) = base a := by
      intro a
      change Polynomial.eval₂ base.toRingHom y (Polynomial.C a) = base a
      rw [Polynomial.eval₂_C]
      rfl
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [hCψ a]; exact hφ_base a
    | add p q hp hq =>
        rw [map_add, hφ_add, hp, hq]
    | monomial n a ih =>
        have hXψ : ψ Polynomial.X = y := by
          change Polynomial.eval₂ base.toRingHom y Polynomial.X = y
          rw [Polynomial.eval₂_X]
        calc
          φ (ψ (Polynomial.C a * Polynomial.X ^ (n + 1)))
              = φ (ψ ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X)) := by
                rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
                    (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by
                  rw [pow_succ]
                  ring]
          _ = φ (ψ (Polynomial.C a * Polynomial.X ^ n) * y) := by
                rw [map_mul, hXψ]
          _ = φ (ψ (Polynomial.C a * Polynomial.X ^ n)) * Polynomial.X :=
                hφ_mul_y _
          _ = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [ih]
          _ = Polynomial.C a * Polynomial.X ^ (n + 1) := by
                rw [pow_succ]
                ring
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a b hab
      calc a = φ (ψ a) := (hφψ a).symm
        _ = φ (ψ b) := by rw [hab]
        _ = b := hφψ b
    · intro b
      exact ⟨φ b, hψφ b⟩
  exact (AlgEquiv.ofBijective ψ hbij).symm

end HodgeAtoms

