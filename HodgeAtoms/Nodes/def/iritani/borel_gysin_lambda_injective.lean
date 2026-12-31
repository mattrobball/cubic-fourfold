module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- Pure algebra behind the Gysin-sequence proof of freeness of equivariant cohomology.
If `lam` has degree `2`, `res` degree `0`, `del` degree `-1`, the degreewise Gysin
sequence is exact, `L` has degree `2` and commutes with the sequence up to a sign, and
`L` satisfies hard Lefschetz on the ordinary graded space `H`, then `lam` is injective
in every degree. -/
theorem borelGysinLambda_injective
    {K : Type*} [Field K]
    {HT H : Type*} [AddCommGroup HT] [Module K HT]
    [AddCommGroup H] [Module K H]
    (HTg : ℤ → Submodule K HT) (Hg : ℤ → Submodule K H)
    (lam : HT →ₗ[K] HT) (res : HT →ₗ[K] H) (del : H →ₗ[K] HT)
    (LT : Module.End K HT) (LH : Module.End K H)
    (s : K)
    (hlam : ∀ {k : ℤ} {u : HT}, u ∈ HTg k → lam u ∈ HTg (k + 2))
    (hres : ∀ {k : ℤ} {u : HT}, u ∈ HTg k → res u ∈ Hg k)
    (hdel : ∀ {k : ℤ} {u : H}, u ∈ Hg k → del u ∈ HTg (k - 1))
    (hLT : ∀ {k : ℤ} {u : HT}, u ∈ HTg k → LT u ∈ HTg (k + 2))
    (hLH : ∀ {k : ℤ} {u : H}, u ∈ Hg k → LH u ∈ Hg (k + 2))
    (hkerRes : ∀ (k : ℤ) (u : HT), u ∈ HTg k →
      (res u = 0 ↔ ∃ v : HT, v ∈ HTg (k - 2) ∧ lam v = u))
    (hkerLam : ∀ (k : ℤ) (u : HT), u ∈ HTg k →
      (lam u = 0 ↔ ∃ v : H, v ∈ Hg (k + 1) ∧ del v = u))
    (hkerDel : ∀ (k : ℤ) (u : H), u ∈ Hg k →
      (del u = 0 ↔ ∃ v : HT, v ∈ HTg k ∧ res v = u))
    (hLamLT : ∀ u : HT, LT (lam u) = lam (LT u))
    (hResLH : ∀ u : HT, res (LT u) = LH (res u))
    (hDelLH : ∀ u : H, del (LH u) = s • LT (del u))
    (hs : s = 1 ∨ s = -1)
    (n : ℕ)
    (hHT_zero : ∀ k : ℤ, k < 0 → ∀ u : HT, u ∈ HTg k → u = 0)
    (hH_below : ∀ k : ℤ, k < 0 → ∀ u : H, u ∈ Hg k → u = 0)
    (hH_above : ∀ k : ℤ, 2 * (n : ℤ) < k → ∀ u : H, u ∈ Hg k → u = 0)
    (hHL : ∀ j : ℕ, (j : ℤ) ≤ n → ∀ x : H, x ∈ Hg ((n : ℤ) + j) →
      ∃! y : H, y ∈ Hg ((n : ℤ) - j) ∧ (LH ^ j) y = x) :
    ∀ (k : ℤ) (u : HT), u ∈ HTg k → lam u = 0 → u = 0 := by
  classical
  intro k u hu hlamu
  -- Powers of `lam` commute with `LT`.
  have hLamLT_pow : ∀ (a : ℕ) (x : HT), LT ((lam ^ a) x) = (lam ^ a) (LT x) := by
    intro a
    induction a with
    | zero =>
        intro x
        simp
    | succ a ih =>
        intro x
        calc
          LT ((lam ^ (a + 1)) x)
              = LT (lam ((lam ^ a) x)) := by
                rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
          _ = lam (LT ((lam ^ a) x)) := hLamLT _
          _ = lam ((lam ^ a) (LT x)) := by rw [ih x]
          _ = (lam ^ (a + 1)) (LT x) := by
                rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
  -- Homogeneity of powers of `lam`.
  have hlam_pow_mem : ∀ (a : ℕ) (k0 : ℤ) (x : HT), x ∈ HTg k0 →
      (lam ^ a) x ∈ HTg (k0 + 2 * (a : ℤ)) := by
    intro a
    induction a with
    | zero =>
        intro k0 x hx
        simpa using hx
    | succ a ih =>
        intro k0 x hx
        have h1 : (lam ^ a) x ∈ HTg (k0 + 2 * (a : ℤ)) := ih k0 x hx
        have h2 : lam ((lam ^ a) x) ∈ HTg ((k0 + 2 * (a : ℤ)) + 2) := hlam h1
        have hpow : (lam ^ (a + 1)) x = lam ((lam ^ a) x) := by
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        have hidx : (k0 + 2 * (a : ℤ)) + 2 = k0 + 2 * ((a + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hpow, ← hidx]
        exact h2
  -- Homogeneity of powers of `LH`.
  have hLH_pow_mem : ∀ (a : ℕ) (k0 : ℤ) (x : H), x ∈ Hg k0 →
      (LH ^ a) x ∈ Hg (k0 + 2 * (a : ℤ)) := by
    intro a
    induction a with
    | zero =>
        intro k0 x hx
        simpa using hx
    | succ a ih =>
        intro k0 x hx
        have h1 : (LH ^ a) x ∈ Hg (k0 + 2 * (a : ℤ)) := ih k0 x hx
        have h2 : LH ((LH ^ a) x) ∈ Hg ((k0 + 2 * (a : ℤ)) + 2) := hLH h1
        have hpow : (LH ^ (a + 1)) x = LH ((LH ^ a) x) := by
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        have hidx : (k0 + 2 * (a : ℤ)) + 2 = k0 + 2 * ((a + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hpow, ← hidx]
        exact h2
  -- Every nonzero class of nonnegative degree is a power of `lam` times a class with
  -- nonzero restriction.
  have decomp_nonneg : ∀ (r : ℕ) (x : HT), x ∈ HTg (r : ℤ) → x ≠ 0 →
      ∃ (a : ℕ) (y : HT), y ∈ HTg ((r : ℤ) - 2 * (a : ℤ)) ∧
        res y ≠ 0 ∧ (lam ^ a) y = x := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro x hx hxne
        by_cases hrx : res x = 0
        · obtain ⟨v, hvmem, hlamv⟩ := (hkerRes (r : ℤ) x hx).mp hrx
          have hvne : v ≠ 0 := by
            intro hv0
            exact hxne (by rw [← hlamv, hv0, map_zero])
          have hr2 : 2 ≤ r := by
            by_contra h
            have hlt : r < 2 := by omega
            have hneg : (r : ℤ) - 2 < 0 := by omega
            exact hvne (hHT_zero ((r : ℤ) - 2) hneg v hvmem)
          have hvmem' : v ∈ HTg ((r - 2 : ℕ) : ℤ) := by
            have hidx : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
            rwa [hidx]
          obtain ⟨a, y, hymem, hyres, hylam⟩ :=
            ih (r - 2) (by omega) v hvmem' hvne
          refine ⟨a + 1, y, ?_, hyres, ?_⟩
          · have hidx : ((r - 2 : ℕ) : ℤ) - 2 * (a : ℤ) =
                (r : ℤ) - 2 * ((a + 1 : ℕ) : ℤ) := by
              push_cast
              omega
            rwa [hidx] at hymem
          · calc
              (lam ^ (a + 1)) y = lam ((lam ^ a) y) := by
                rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
              _ = lam v := by rw [hylam]
              _ = x := hlamv
        · refine ⟨0, x, ?_, hrx, ?_⟩
          · simpa using hx
          · simp
  have decomp : ∀ (k0 : ℤ) (x : HT), x ∈ HTg k0 → x ≠ 0 →
      ∃ (a : ℕ) (y : HT), y ∈ HTg (k0 - 2 * (a : ℤ)) ∧
        res y ≠ 0 ∧ (lam ^ a) y = x := by
    intro k0 x hx hxne
    have hk0 : 0 ≤ k0 := by
      by_contra h
      have hklt : k0 < 0 := by omega
      exact hxne (hHT_zero k0 hklt x hx)
    have hcast : ((k0.toNat : ℕ) : ℤ) = k0 := Int.toNat_of_nonneg hk0
    have hx' : x ∈ HTg ((k0.toNat : ℕ) : ℤ) := by rwa [hcast]
    obtain ⟨a, y, hymem, hyres, hylam⟩ := decomp_nonneg k0.toNat x hx' hxne
    refine ⟨a, y, ?_, hyres, hylam⟩
    rwa [hcast] at hymem
  -- Least `m` with a nonzero restriction killed by `lam^(m+1)`.
  by_contra hune
  obtain ⟨a0, y0, hy0mem, hy0res, hy0lam⟩ := decomp k u hu hune
  let P : ℕ → Prop := fun m =>
    ∃ (j : ℤ) (y : HT), y ∈ HTg j ∧ res y ≠ 0 ∧ (lam ^ (m + 1)) y = 0
  have hPa0 : P a0 := by
    refine ⟨k - 2 * (a0 : ℤ), y0, hy0mem, hy0res, ?_⟩
    have hpow : (lam ^ (a0 + 1)) y0 = lam ((lam ^ a0) y0) := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow, hy0lam, hlamu]
  have hP : ∃ m, P m := ⟨a0, hPa0⟩
  let m : ℕ := Nat.find hP
  have hm_spec : P m := by simpa [m] using Nat.find_spec hP
  have hm_min : ∀ m' < m, ¬ P m' := by
    intro m' hm'
    have hm'' : m' < Nat.find hP := by simpa [m] using hm'
    simpa [m] using Nat.find_min hP hm''
  let D : ℤ := 2 * (m : ℤ) + 1
  -- Well-definedness of the secondary operation `d`.
  have hwell : ∀ (k0 : ℤ) (z : HT), z ∈ HTg (k0 - D) →
      (lam ^ m) z = 0 → res z = 0 := by
    intro k0 z hz hz0
    by_cases hm0 : m = 0
    · have hz_zero : z = 0 := by
        rw [hm0] at hz0
        simpa using hz0
      rw [hz_zero, map_zero]
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      by_contra hresz
      have hz0' : (lam ^ (m' + 1)) z = 0 := by
        rwa [hm'] at hz0
      have hPm' : P m' := ⟨k0 - D, z, hz, hresz, hz0'⟩
      exact hm_min m' (by omega) hPm'
  -- Preimages under `lam^m`.
  have hpre : ∀ (k0 : ℤ) (x : H), x ∈ Hg k0 →
      ∃ y : HT, y ∈ HTg (k0 - D) ∧ (lam ^ m) y = del x := by
    intro k0 x hx
    have hdelx_mem : del x ∈ HTg (k0 - 1) := hdel hx
    have hlamdel : lam (del x) = 0 := by
      apply (hkerLam (k0 - 1) (del x) hdelx_mem).mpr
      refine ⟨x, ?_, rfl⟩
      have hidx : (k0 - 1) + 1 = k0 := by omega
      simpa [hidx] using hx
    by_cases hz : del x = 0
    · refine ⟨0, (HTg (k0 - D)).zero_mem, ?_⟩
      simp [hz]
    · obtain ⟨a, y, hymem, hyres, hylam⟩ :=
        decomp (k0 - 1) (del x) hdelx_mem hz
      have hpa : P a := by
        refine ⟨(k0 - 1) - 2 * (a : ℤ), y, hymem, hyres, ?_⟩
        have hpow : (lam ^ (a + 1)) y = lam ((lam ^ a) y) := by
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        rw [hpow, hylam, hlamdel]
      have hma : m ≤ a := by
        by_contra h
        have hlt : a < m := by omega
        exact hm_min a hlt hpa
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hma
      refine ⟨(lam ^ r) y, ?_, ?_⟩
      · have h1 : (lam ^ r) y ∈
            HTg (((k0 - 1) - 2 * ((m + r : ℕ) : ℤ)) + 2 * (r : ℤ)) :=
          hlam_pow_mem r ((k0 - 1) - 2 * ((m + r : ℕ) : ℤ)) y hymem
        have hidx : ((k0 - 1) - 2 * ((m + r : ℕ) : ℤ)) + 2 * (r : ℤ) =
            k0 - D := by
          dsimp [D]
          push_cast
          omega
        rwa [hidx] at h1
      · have hpowadd : (lam ^ m) ((lam ^ r) y) = (lam ^ (m + r)) y := by
          rw [pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
        exact hpowadd.trans hylam
  -- Define the secondary degree `-(2m+1)` operation `d`.
  let dFun : ∀ (k0 : ℤ), Hg k0 → Hg (k0 - D) := fun k0 x =>
    Subtype.mk (res (Classical.choose (hpre k0 (x : H) x.2)))
      (hres (Classical.choose_spec (hpre k0 (x : H) x.2)).1)
  have dFun_add : ∀ (k0 : ℤ) (x y : Hg k0), dFun k0 (x + y) = dFun k0 x + dFun k0 y := by
    intro k0 x y
    apply Subtype.ext
    let zx : HT := Classical.choose (hpre k0 (x : H) x.2)
    let zy : HT := Classical.choose (hpre k0 (y : H) y.2)
    let zxy : HT := Classical.choose (hpre k0 ((x + y : Hg k0) : H) (x + y).2)
    have hzx : zx ∈ HTg (k0 - D) ∧ (lam ^ m) zx = del (x : H) :=
      Classical.choose_spec (hpre k0 (x : H) x.2)
    have hzy : zy ∈ HTg (k0 - D) ∧ (lam ^ m) zy = del (y : H) :=
      Classical.choose_spec (hpre k0 (y : H) y.2)
    have hzxy : zxy ∈ HTg (k0 - D) ∧
        (lam ^ m) zxy = del (((x + y : Hg k0) : H)) :=
      Classical.choose_spec (hpre k0 ((x + y : Hg k0) : H) (x + y).2)
    dsimp only [dFun]
    change res (Classical.choose (hpre k0 ((x + y : Hg k0) : H) (x + y).2)) =
      res (Classical.choose (hpre k0 (x : H) x.2)) +
        res (Classical.choose (hpre k0 (y : H) y.2))
    have hmem : zxy - (zx + zy) ∈ HTg (k0 - D) :=
      (HTg (k0 - D)).sub_mem hzxy.1 ((HTg (k0 - D)).add_mem hzx.1 hzy.1)
    have hlamzero : (lam ^ m) (zxy - (zx + zy)) = 0 := by
      rw [map_sub, map_add, hzxy.2, hzx.2, hzy.2]
      have hdeladd : del (((x + y : Hg k0) : H)) = del (x : H) + del (y : H) := by
        rw [show ((x + y : Hg k0) : H) = (x : H) + (y : H) from rfl]
        exact map_add del (x : H) (y : H)
      rw [hdeladd, sub_self]
    have hreszero := hwell k0 _ hmem hlamzero
    have hres_eq : res zxy - (res zx + res zy) = 0 := by
      simpa [map_sub, map_add] using hreszero
    exact sub_eq_zero.mp hres_eq
  have dFun_smul : ∀ (k0 : ℤ) (c : K) (x : Hg k0),
      dFun k0 (c • x) = c • dFun k0 x := by
    intro k0 c x
    apply Subtype.ext
    let zx : HT := Classical.choose (hpre k0 (x : H) x.2)
    let zcx : HT := Classical.choose (hpre k0 ((c • x : Hg k0) : H) (c • x).2)
    have hzx : zx ∈ HTg (k0 - D) ∧ (lam ^ m) zx = del (x : H) :=
      Classical.choose_spec (hpre k0 (x : H) x.2)
    have hzcx : zcx ∈ HTg (k0 - D) ∧
        (lam ^ m) zcx = del (((c • x : Hg k0) : H)) :=
      Classical.choose_spec (hpre k0 ((c • x : Hg k0) : H) (c • x).2)
    dsimp only [dFun]
    change res (Classical.choose (hpre k0 ((c • x : Hg k0) : H) (c • x).2)) =
      c • res (Classical.choose (hpre k0 (x : H) x.2))
    have hmem : zcx - c • zx ∈ HTg (k0 - D) :=
      (HTg (k0 - D)).sub_mem hzcx.1 ((HTg (k0 - D)).smul_mem c hzx.1)
    have hlamzero : (lam ^ m) (zcx - c • zx) = 0 := by
      rw [map_sub, map_smul, hzcx.2, hzx.2]
      have hdelsmul : del (((c • x : Hg k0) : H)) = c • del (x : H) := by
        rw [show ((c • x : Hg k0) : H) = c • (x : H) from rfl]
        exact map_smul del c (x : H)
      rw [hdelsmul, sub_self]
    have hreszero := hwell k0 _ hmem hlamzero
    have hres_eq : res zcx - c • res zx = 0 := by
      simpa [map_sub, map_smul] using hreszero
    exact sub_eq_zero.mp hres_eq
  let dLin : ∀ (k0 : ℤ), Hg k0 →ₗ[K] Hg (k0 - D) := fun k0 =>
    { toFun := dFun k0
      map_add' := dFun_add k0
      map_smul' := dFun_smul k0 }
  let dVal : ∀ (k0 : ℤ) (x : H), x ∈ Hg k0 → H := fun k0 x hx =>
    res (Classical.choose (hpre k0 x hx))
  have dVal_eq_dLin : ∀ (k0 : ℤ) (x : H) (hx : x ∈ Hg k0),
      dVal k0 x hx = ((dLin k0 ⟨x, hx⟩ : Hg (k0 - D)) : H) := by
    intro k0 x hx
    rfl
  have dVal_congr_index : ∀ (k0 k1 : ℤ) (hkk : k0 = k1) (x : H)
      (hx : x ∈ Hg k0) (hx' : x ∈ Hg k1),
      dVal k0 x hx = dVal k1 x hx' := by
    intro k0 k1 hkk x hx hx'
    subst k1
    rfl
  have dVal_congr_elem : ∀ (k0 : ℤ) (x x' : H) (hxx : x = x')
      (hx : x ∈ Hg k0) (hx' : x' ∈ Hg k0),
      dVal k0 x hx = dVal k0 x' hx' := by
    intro k0 x x' hxx hx hx'
    subst x'
    rfl
  have hD_of_pre : ∀ (k0 : ℤ) (x : H) (hx : x ∈ Hg k0) (y : HT),
      y ∈ HTg (k0 - D) → (lam ^ m) y = del x → dVal k0 x hx = res y := by
    intro k0 x hx y hym hylamdel
    let z : HT := Classical.choose (hpre k0 x hx)
    have hz : z ∈ HTg (k0 - D) ∧ (lam ^ m) z = del x :=
      Classical.choose_spec (hpre k0 x hx)
    change res z = res y
    have hmem : z - y ∈ HTg (k0 - D) :=
      (HTg (k0 - D)).sub_mem hz.1 hym
    have hlamzero : (lam ^ m) (z - y) = 0 := by
      rw [map_sub, hz.2, hylamdel, sub_self]
    have hreszero := hwell k0 _ hmem hlamzero
    have hres_eq : res z - res y = 0 := by
      simpa [map_sub] using hreszero
    exact sub_eq_zero.mp hres_eq
  have hDZeroVal : ∀ (k0 : ℤ) (h0 : (0 : H) ∈ Hg k0), dVal k0 0 h0 = 0 := by
    intro k0 h0
    have h := hD_of_pre k0 0 h0 0 (HTg (k0 - D)).zero_mem (by simp)
    simpa using h
  -- Commutation of `d` with `L`.
  have dComm : ∀ (k0 : ℤ) (x : H) (hx : x ∈ Hg k0),
      dVal (k0 + 2) (LH x) (hLH hx) = s • LH (dVal k0 x hx) := by
    intro k0 x hx
    let z : HT := Classical.choose (hpre k0 x hx)
    have hz : z ∈ HTg (k0 - D) ∧ (lam ^ m) z = del x :=
      Classical.choose_spec (hpre k0 x hx)
    have hzD : dVal k0 x hx = res z := by
      exact hD_of_pre k0 x hx z hz.1 hz.2
    have hLTz_mem : LT z ∈ HTg ((k0 + 2) - D) := by
      have h1 : LT z ∈ HTg ((k0 - D) + 2) := hLT hz.1
      have hidx : (k0 - D) + 2 = (k0 + 2) - D := by
        dsimp [D]
        omega
      rwa [hidx] at h1
    have hsmul_mem : s • LT z ∈ HTg ((k0 + 2) - D) :=
      (HTg ((k0 + 2) - D)).smul_mem s hLTz_mem
    have hDelspec : (lam ^ m) (s • LT z) = del (LH x) := by
      rw [map_smul]
      have hpowcomm : (lam ^ m) (LT z) = LT ((lam ^ m) z) :=
        (hLamLT_pow m z).symm
      rw [hpowcomm, hz.2]
      exact (hDelLH x).symm
    have hres := hD_of_pre (k0 + 2) (LH x) (hLH hx) (s • LT z) hsmul_mem hDelspec
    rw [hres, map_smul, hResLH z, ← hzD]
  -- Commutation of `d` with powers of `L`.
  have dCommPow : ∀ (q : ℕ) (k0 : ℤ) (x : H) (hx : x ∈ Hg k0),
      dVal (k0 + 2 * (q : ℤ)) ((LH ^ q) x) (hLH_pow_mem q k0 x hx) =
        (s ^ q) • (LH ^ q) (dVal k0 x hx) := by
    intro q
    induction q with
    | zero =>
        intro k0 x hx
        have hk : k0 + 2 * ((0 : ℕ) : ℤ) = k0 := by simp
        have hpow0 : (LH ^ (0 : ℕ)) x = x := by simp
        have h1 : dVal (k0 + 2 * ((0 : ℕ) : ℤ)) ((LH ^ (0 : ℕ)) x)
            (hLH_pow_mem 0 k0 x hx) = dVal k0 x hx := by
          simp
        rw [h1]
        simp
    | succ q ih =>
        intro k0 x hx
        have hmem_q : (LH ^ q) x ∈ Hg (k0 + 2 * (q : ℤ)) :=
          hLH_pow_mem q k0 x hx
        have hidx : k0 + 2 * ((q + 1 : ℕ) : ℤ) = (k0 + 2 * (q : ℤ)) + 2 := by
          push_cast
          ring
        have hpow : (LH ^ (q + 1)) x = LH ((LH ^ q) x) := by
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        have h2 : dVal (k0 + 2 * ((q + 1 : ℕ) : ℤ)) ((LH ^ (q + 1)) x)
            (hLH_pow_mem (q + 1) k0 x hx) =
            dVal ((k0 + 2 * (q : ℤ)) + 2) (LH ((LH ^ q) x)) (hLH hmem_q) := by
          simp only [hidx, hpow]
        have hstep := dComm (k0 + 2 * (q : ℤ)) ((LH ^ q) x) hmem_q
        have hrec := ih k0 x hx
        rw [h2, hstep, hrec, map_smul]
        calc
          s • ((s ^ q) • LH ((LH ^ q) (dVal k0 x hx)))
              = (s * s ^ q) • LH ((LH ^ q) (dVal k0 x hx)) := by
                rw [smul_smul]
          _ = s ^ (q + 1) • (LH ^ (q + 1)) (dVal k0 x hx) := by
                have hscalar : s * s ^ q = s ^ (q + 1) := by
                  rw [pow_succ']
                have hL : LH ((LH ^ q) (dVal k0 x hx)) =
                    (LH ^ (q + 1)) (dVal k0 x hx) := by
                  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
                rw [hscalar, hL]
  -- Hard Lefschetz gives injectivity of the relevant powers of `LH`.
  have hHL_inj : ∀ (q : ℕ), (q : ℤ) ≤ n → ∀ (y : H),
      y ∈ Hg ((n : ℤ) - q) → (LH ^ q) y = 0 → y = 0 := by
    intro q hq y hy hy0
    rcases hHL q hq 0 (Hg ((n : ℤ) + q)).zero_mem with ⟨z, hzP, huniq⟩
    have h0P : (0 : H) ∈ Hg ((n : ℤ) - q) ∧ (LH ^ q) 0 = 0 :=
      ⟨(Hg ((n : ℤ) - q)).zero_mem, by simp⟩
    have hz0 : z = 0 := (huniq 0 h0P).symm
    have hyP : y ∈ Hg ((n : ℤ) - q) ∧ (LH ^ q) y = 0 := ⟨hy, hy0⟩
    have hyz : y = z := huniq y hyP
    rw [hyz, hz0]
  -- Vanishing of `d` on primitive classes.
  have hPrimitive : ∀ (j : ℕ), j ≤ n → ∀ (x : H) (hx : x ∈ Hg ((n : ℤ) - (j : ℤ))),
      (LH ^ (j + 1)) x = 0 → dVal ((n : ℤ) - (j : ℤ)) x hx = 0 := by
    intro j hj x hx hprim
    let kd : ℤ := (n : ℤ) - (j : ℤ)
    have hq := dCommPow (j + 1) kd x hx
    have hmem_zero : (LH ^ (j + 1)) x ∈ Hg (kd + 2 * ((j + 1 : ℕ) : ℤ)) :=
      hLH_pow_mem (j + 1) kd x hx
    have hleft : dVal (kd + 2 * ((j + 1 : ℕ) : ℤ)) ((LH ^ (j + 1)) x)
        hmem_zero = 0 := by
      have hmem_zero0 : (0 : H) ∈ Hg (kd + 2 * ((j + 1 : ℕ) : ℤ)) := by
        rw [← hprim]
        exact hmem_zero
      have h0 := hDZeroVal _ hmem_zero0
      simpa [hprim] using h0
    have hs0 : s ≠ 0 := by
      rcases hs with h | h
      · rw [h]
        exact one_ne_zero
      · rw [h]
        exact neg_ne_zero.mpr one_ne_zero
    have hsne : s ^ (j + 1) ≠ 0 := pow_ne_zero _ hs0
    have hq0 : s ^ (j + 1) •
        (LH ^ (j + 1)) (dVal kd x hx) = 0 := by
      rw [hleft] at hq
      exact hq.symm
    have hpow_d_zero : (LH ^ (j + 1)) (dVal kd x hx) = 0 :=
      (smul_eq_zero.mp hq0).resolve_left hsne
    have hdmem : dVal kd x hx ∈ Hg (kd - D) := by
      rw [dVal_eq_dLin]
      exact (dLin kd ⟨x, hx⟩).2
    let qHL : ℕ := j + 2 * m + 1
    have hidxdeg : kd - D = (n : ℤ) - (qHL : ℤ) := by
      dsimp [kd, D, qHL]
      push_cast
      ring
    by_cases hle : qHL ≤ n
    · have hpow_q : (LH ^ qHL) (dVal kd x hx) = 0 := by
        have hqeq : qHL = 2 * m + (j + 1) := by
          dsimp [qHL]
          omega
        rw [hqeq, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply,
          hpow_d_zero, map_zero]
      have hmem_n : dVal kd x hx ∈ Hg ((n : ℤ) - (qHL : ℤ)) := by
        rwa [hidxdeg] at hdmem
      have hlez : ((qHL : ℕ) : ℤ) ≤ n := by exact_mod_cast hle
      exact hHL_inj qHL hlez _ hmem_n hpow_q
    · have hneg : kd - D < 0 := by
        rw [hidxdeg]
        omega
      exact hH_below (kd - D) hneg (dVal kd x hx) hdmem
  -- Primitive decomposition in degrees at most `n`.
  have hPrimDec : ∀ (j : ℕ), j ≤ n → ∀ (x : H) (hx : x ∈ Hg ((n : ℤ) - (j : ℤ))),
      ∃ (x0 y : H), x0 ∈ Hg ((n : ℤ) - (j : ℤ)) ∧
        y ∈ Hg ((n : ℤ) - (j : ℤ) - 2) ∧
        (LH ^ (j + 1)) x0 = 0 ∧ x = x0 + LH y := by
    intro j hj x hx
    by_cases hjj : j + 2 ≤ n
    · have hj2z : ((j + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast hjj
      have htarget_mem : (LH ^ (j + 1)) x ∈ Hg ((n : ℤ) + ((j + 2 : ℕ) : ℤ)) := by
        have h1 := hLH_pow_mem (j + 1) ((n : ℤ) - (j : ℤ)) x hx
        have hidx : ((n : ℤ) - (j : ℤ)) + 2 * ((j + 1 : ℕ) : ℤ) =
            (n : ℤ) + ((j + 2 : ℕ) : ℤ) := by
          push_cast
          omega
        rwa [hidx] at h1
      rcases hHL (j + 2) hj2z ((LH ^ (j + 1)) x) htarget_mem with
        ⟨y, ⟨hymem, hyeq⟩, -⟩
      have hymem' : y ∈ Hg ((n : ℤ) - (j : ℤ) - 2) := by
        have hidx : (n : ℤ) - ((j + 2 : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) - 2 := by
          push_cast
          omega
        rwa [hidx] at hymem
      have hLHy_mem : LH y ∈ Hg ((n : ℤ) - (j : ℤ)) := by
        have h1 : LH y ∈ Hg (((n : ℤ) - (j : ℤ) - 2) + 2) := hLH hymem'
        have hidx : ((n : ℤ) - (j : ℤ) - 2) + 2 = (n : ℤ) - (j : ℤ) := by omega
        rwa [hidx] at h1
      refine ⟨x - LH y, y, ?_, hymem', ?_, ?_⟩
      · exact (Hg ((n : ℤ) - (j : ℤ))).sub_mem hx hLHy_mem
      · have hpow_succ : (LH ^ (j + 1)) (LH y) = (LH ^ (j + 2)) y := by
          rw [show j + 2 = (j + 1) + 1 by omega]
          conv_rhs =>
            rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
        rw [map_sub, hpow_succ, hyeq, sub_self]
      · rw [sub_add_cancel]
    · have hjlarge : n < j + 2 := by omega
      refine ⟨x, 0, hx, ?_, ?_, ?_⟩
      · exact (Hg ((n : ℤ) - (j : ℤ) - 2)).zero_mem
      · have hmem := hLH_pow_mem (j + 1) ((n : ℤ) - (j : ℤ)) x hx
        have hdeg : ((n : ℤ) - (j : ℤ)) + 2 * ((j + 1 : ℕ) : ℤ) =
            (n : ℤ) + (j : ℤ) + 2 := by
          push_cast
          ring
        have hmem' : (LH ^ (j + 1)) x ∈ Hg ((n : ℤ) + (j : ℤ) + 2) := by
          rwa [hdeg] at hmem
        have hgt : 2 * (n : ℤ) < (n : ℤ) + (j : ℤ) + 2 := by omega
        exact hH_above _ hgt _ hmem'
      · simp
  -- Vanishing of `d` in degrees at most `n`.
  have hkill_le : ∀ (r : ℕ), r ≤ n → ∀ (x : H) (hx : x ∈ Hg (r : ℤ)),
      dVal (r : ℤ) x hx = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro hr x hx
        let j : ℕ := n - r
        have hjr : j ≤ n := by dsimp [j]; omega
        have hidx : (r : ℤ) = (n : ℤ) - (j : ℤ) := by
          dsimp [j]
          rw [Nat.cast_sub hr]
          omega
        have hx' : x ∈ Hg ((n : ℤ) - (j : ℤ)) := by
          rwa [hidx] at hx
        obtain ⟨x0, y, hx0mem, hymem, hx0prim, hxeq⟩ :=
          hPrimDec j hjr x hx'
        have hLHy_mem : LH y ∈ Hg (r : ℤ) := by
          have h1 : LH y ∈ Hg (((n : ℤ) - (j : ℤ) - 2) + 2) := hLH hymem
          have hidx2 : ((n : ℤ) - (j : ℤ) - 2) + 2 = (r : ℤ) := by
            rw [hidx]
            omega
          rwa [hidx2] at h1
        have hx0mem_r : x0 ∈ Hg (r : ℤ) := by rwa [hidx]
        have hsum : (⟨x, hx⟩ : Hg (r : ℤ)) =
            ⟨x0, hx0mem_r⟩ + ⟨LH y, hLHy_mem⟩ := by
          apply Subtype.ext
          exact hxeq
        have hlin : dVal (r : ℤ) x hx =
            dVal (r : ℤ) x0 hx0mem_r + dVal (r : ℤ) (LH y) hLHy_mem := by
          have hlin_sub : dLin (r : ℤ) ⟨x, hx⟩ =
              dLin (r : ℤ) ⟨x0, hx0mem_r⟩ + dLin (r : ℤ) ⟨LH y, hLHy_mem⟩ := by
            rw [hsum]
            exact map_add (dLin (r : ℤ)) ⟨x0, hx0mem_r⟩ ⟨LH y, hLHy_mem⟩
          rw [dVal_eq_dLin, dVal_eq_dLin, dVal_eq_dLin]
          simpa using congrArg
            (fun z : Hg ((r : ℤ) - D) => (z : H)) hlin_sub
        have hdx0 : dVal (r : ℤ) x0 hx0mem_r = 0 := by
          have h := hPrimitive j hjr x0 hx0mem hx0prim
          simpa [hidx] using h
        have hdy : dVal ((n : ℤ) - (j : ℤ) - 2) y hymem = 0 := by
          let k2 : ℤ := (n : ℤ) - (j : ℤ) - 2
          by_cases hlt : k2 < 0
          · have hy0 : y = 0 := hH_below k2 hlt y hymem
            subst y
            exact hDZeroVal k2 hymem
          · have hr2 : 2 ≤ r := by
              by_contra h
              have hlt2 : r < 2 := by omega
              have hk2neg : k2 < 0 := by dsimp [k2]; omega
              exact hlt hk2neg
            have hk2cast : ((r - 2 : ℕ) : ℤ) = k2 := by
              have hrc : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
                exact Nat.cast_sub (by omega : 2 ≤ r)
              rw [hrc]
              dsimp [k2]
              rw [hidx]
            have hymem' : y ∈ Hg (((r - 2 : ℕ) : ℤ)) := by
              rw [hk2cast]
              exact hymem
            have h := ih (r - 2) (by omega) (by omega) y hymem'
            simpa [hk2cast] using h
        have hdLHy : dVal (r : ℤ) (LH y) hLHy_mem = 0 := by
          let k2 : ℤ := (n : ℤ) - (j : ℤ) - 2
          have hcomm := dComm k2 y hymem
          have hk2r : k2 + 2 = (r : ℤ) := by
            dsimp [k2]
            rw [hidx]
            omega
          rw [hdy, map_zero, smul_zero] at hcomm
          simpa [hk2r] using hcomm
        rw [hlin, hdx0, hdLHy, add_zero]
  -- Vanishing of `d` in all degrees `0` to `2n`.
  have hkill_below : ∀ (r : ℕ), r ≤ 2 * n → ∀ (x : H) (hx : x ∈ Hg (r : ℤ)),
      dVal (r : ℤ) x hx = 0 := by
    intro r hr
    by_cases hrn : r ≤ n
    · intro x hx
      exact hkill_le r hrn x hx
    · intro x hx
      have hge : n ≤ r := by omega
      let q : ℕ := r - n
      have hqle : q ≤ n := by dsimp [q]; omega
      have hqlez : ((q : ℕ) : ℤ) ≤ n := by exact_mod_cast hqle
      have hqcast : ((q : ℕ) : ℤ) = (r : ℤ) - (n : ℤ) := by
        dsimp [q]
        exact Nat.cast_sub hge
      have hxdeg : x ∈ Hg ((n : ℤ) + (q : ℤ)) := by
        have hidxq : (n : ℤ) + (q : ℤ) = (r : ℤ) := by
          rw [hqcast]
          omega
        rwa [hidxq]
      rcases hHL q hqlez x hxdeg with ⟨y, ⟨hymemq, hyeq⟩, -⟩
      have hsource_eq : (n : ℤ) - (q : ℤ) = ((2 * n - r : ℕ) : ℤ) := by
        have hcast2 : ((2 * n - r : ℕ) : ℤ) = 2 * (n : ℤ) - (r : ℤ) := by
          rw [Nat.cast_sub (by omega : r ≤ 2 * n)]
          push_cast
          ring
        rw [hcast2, hqcast]
        omega
      have hle2nr : 2 * n - r ≤ n := by omega
      have hymem2 : y ∈ Hg (((2 * n - r : ℕ) : ℤ)) := by
        rwa [hsource_eq] at hymemq
      have hdy2 : dVal (((2 * n - r : ℕ) : ℤ)) y hymem2 = 0 :=
        hkill_le (2 * n - r) hle2nr y hymem2
      have hdy_source : dVal ((n : ℤ) - (q : ℤ)) y hymemq = 0 := by
        rw [dVal_congr_index ((n : ℤ) - (q : ℤ)) ((2 * n - r : ℕ) : ℤ)
          hsource_eq y hymemq hymem2]
        exact hdy2
      have hcomm := dCommPow q ((n : ℤ) - (q : ℤ)) y hymemq
      have hmemq_pow : (LH ^ q) y ∈ Hg (((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ)) :=
        hLH_pow_mem q ((n : ℤ) - (q : ℤ)) y hymemq
      have hidxr : ((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ) = (r : ℤ) := by
        rw [hqcast]
        omega
      have hxq : x ∈ Hg (((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ)) := by
        rw [hidxr]
        exact hx
      have hcomm_x : dVal (((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ)) x hxq =
          (s ^ q) • (LH ^ q) (dVal ((n : ℤ) - (q : ℤ)) y hymemq) := by
        rw [dVal_congr_elem (((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ))
          x ((LH ^ q) y) hyeq.symm hxq hmemq_pow]
        exact hcomm
      rw [hdy_source, map_zero, smul_zero] at hcomm_x
      rw [dVal_congr_index (r : ℤ) (((n : ℤ) - (q : ℤ)) + 2 * (q : ℤ))
        hidxr.symm x hx hxq]
      exact hcomm_x
  -- Vanishing of `d` in all degrees.
  have hkill_all : ∀ (k0 : ℤ) (x : H) (hx : x ∈ Hg k0), dVal k0 x hx = 0 := by
    intro k0 x hx
    by_cases hneg : k0 < 0
    · have hx0 : x = 0 := hH_below k0 hneg x hx
      subst x
      exact hDZeroVal k0 hx
    · by_cases hbig : 2 * (n : ℤ) < k0
      · have hx0 : x = 0 := hH_above k0 hbig x hx
        subst x
        exact hDZeroVal k0 hx
      · have hkge : 0 ≤ k0 := by omega
        have hkle : k0 ≤ 2 * (n : ℤ) := by omega
        have hcast : ((k0.toNat : ℕ) : ℤ) = k0 := Int.toNat_of_nonneg hkge
        have hleNat : k0.toNat ≤ 2 * n := by omega
        have hx' : x ∈ Hg ((k0.toNat : ℕ) : ℤ) := by rwa [hcast]
        have hval := hkill_below k0.toNat hleNat x hx'
        simpa [hcast] using hval
  -- The minimal `y0` produces a class `x` with `d x ≠ 0`, contradicting `hkill_all`.
  rcases hm_spec with ⟨k0, y0, hy0mem, hy0res, hy0zero⟩
  let z : HT := (lam ^ m) y0
  have hzmem : z ∈ HTg (k0 + 2 * (m : ℤ)) :=
    hlam_pow_mem m k0 y0 hy0mem
  have hlamz : lam z = 0 := by
    have hpow : (lam ^ (m + 1)) y0 = lam ((lam ^ m) y0) := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow] at hy0zero
    exact hy0zero
  rcases (hkerLam (k0 + 2 * (m : ℤ)) z hzmem).mp hlamz with
    ⟨x, hxmem, hdelx⟩
  let kx : ℤ := (k0 + 2 * (m : ℤ)) + 1
  have hxmem' : x ∈ Hg kx := hxmem
  have hidxy : kx - D = k0 := by
    dsimp [kx, D]
    omega
  have hy0mem' : y0 ∈ HTg (kx - D) := by rwa [hidxy]
  have hpowpre : (lam ^ m) y0 = del x := by
    rw [hdelx]
  have hDx : dVal kx x hxmem' = res y0 :=
    hD_of_pre kx x hxmem' y0 hy0mem' hpowpre
  have hzero := hkill_all kx x hxmem'
  rw [hDx] at hzero
  exact hy0res hzero

end HodgeAtoms
