module

public import Mathlib

public section

namespace HodgeAtoms

open Classical

/-- The pure lattice energy bounds and finiteness for the blowup chamber support. -/
theorem blowupLatticeEnergyFiniteness
    {Λ D : Type} [AddCommGroup Λ]
    (QW CXt : AddSubmonoid Λ) (sGen qGen yGen : Λ)
    (EW : QW →+ ℝ) (ℓ : Λ →+ ℝ)
    (coord : D → Λ) (P : D → ℤ → Prop)
    (hsne : sGen ≠ 0) (hqne : qGen ≠ 0)
    (hsC : sGen ∈ CXt) (hqC : qGen ∈ CXt)
    (hysum : yGen = qGen + sGen)
    (hQW : ∀ d, coord d ∈ QW)
    (hcoord_inj : Function.Injective coord)
    (hℓpos : ∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l)
    (hEWpos : ∀ q : QW, q ≠ 0 → 0 < EW q)
    (hℓEW : ∀ q : QW, ℓ q.val = EW q)
    (hneg : ∀ (d : D) (k : ℤ), k < 0 → P d k →
      ∃ gam : QW, coord d = gam.val + (-k).toNat • yGen ∧
        coord d + k • sGen = gam.val + (-k).toNat • qGen)
    (hfinQW : ∀ E : ℝ, {q : QW | ℓ q.val ≤ E}.Finite) :
    let exponent : D → ℤ → Λ := fun d k => coord d + k • sGen
    0 < ℓ sGen ∧ 0 < ℓ qGen ∧ (∀ q : QW, q ≠ 0 → 0 < EW q) ∧
      (∀ (q : QW) (n : ℕ), ℓ (q.val + n • sGen) = EW q + (n : ℝ) * ℓ sGen) ∧
      (∀ (q : QW) (n : ℕ), ℓ (q.val + n • qGen) = EW q + (n : ℝ) * ℓ qGen) ∧
      (∀ E : ℝ, ∃ B : ℝ, ∀ (d : D) (k : ℤ), P d k →
        ℓ (exponent d k) ≤ E → (|k| : ℝ) ≤ B ∧
        (∀ gam : QW, coord d = gam.val + (-k).toNat • yGen → EW gam ≤ B) ∧
        ∀ q : QW, coord d = q.val → EW q ≤ B) ∧
      (∀ E : ℝ, {p : D × ℤ | ℓ (exponent p.1 p.2) ≤ E ∧ P p.1 p.2}.Finite) := by
  intro exponent
  have hEWnonneg : ∀ q : QW, 0 ≤ EW q := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp
    · exact le_of_lt (hEWpos q hq)
  have hℓEW_apply : ∀ (x : Λ) (hx : x ∈ QW), ℓ x = EW ⟨x, hx⟩ := by
    intro x hx
    have h := hℓEW ⟨x, hx⟩
    simpa using h
  have hs_pos : 0 < ℓ sGen := hℓpos sGen hsC hsne
  have hq_pos : 0 < ℓ qGen := hℓpos qGen hqC hqne
  let m : ℝ := min (ℓ sGen) (ℓ qGen)
  have hm_pos : 0 < m := lt_min hs_pos hq_pos
  have hm_le_s : m ≤ ℓ sGen := min_le_left _ _
  have hm_le_q : m ≤ ℓ qGen := min_le_right _ _
  have hexp_unfold : ∀ (d : D) (k : ℤ), exponent d k = coord d + k • sGen := fun _ _ => rfl
  have hℓ_add_nsmul_s : ∀ (x : Λ) (n : ℕ), ℓ (x + n • sGen) = ℓ x + (n : ℝ) * ℓ sGen := by
    intro x n
    rw [map_add, map_nsmul]
    simp [nsmul_eq_mul]
  have hℓ_add_nsmul_q : ∀ (x : Λ) (n : ℕ), ℓ (x + n • qGen) = ℓ x + (n : ℝ) * ℓ qGen := by
    intro x n
    rw [map_add, map_nsmul]
    simp [nsmul_eq_mul]
  have hzsmul_real : ∀ (k : ℤ) (x : Λ), ℓ (k • x) = (k : ℝ) * ℓ x := by
    intro k x
    rw [map_zsmul, zsmul_eq_mul]
  have hkabs_neg : ∀ {k : ℤ}, k < 0 → (|k| : ℝ) = ((-k).toNat : ℝ) := by
    intro k hk
    have htoNat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have habs : |k| = -k := abs_of_neg hk
    calc (|k| : ℝ) = ((-k : ℤ) : ℝ) := by exact_mod_cast habs
      _ = ((-k).toNat : ℝ) := by exact_mod_cast htoNat.symm
  have hkabs_nonneg : ∀ {k : ℤ}, 0 ≤ k → (|k| : ℝ) = (k : ℝ) := by
    intro k hk
    exact_mod_cast abs_of_nonneg hk
  have hneg_eval : ∀ {d : D} {k : ℤ} (_hk : k < 0) (_hP : P d k) (gam : QW),
      coord d = gam.val + (-k).toNat • yGen →
      coord d + k • sGen = gam.val + (-k).toNat • qGen →
      ℓ (exponent d k) = EW gam + ((-k).toNat : ℝ) * ℓ qGen := by
    intro d k hk hP gam hcoord hexp
    calc ℓ (exponent d k) = ℓ (coord d + k • sGen) := by rw [hexp_unfold]
      _ = ℓ (gam.val + (-k).toNat • qGen) := by rw [hexp]
      _ = ℓ gam.val + ((-k).toNat : ℝ) * ℓ qGen := hℓ_add_nsmul_q gam.val (-k).toNat
      _ = EW gam + ((-k).toNat : ℝ) * ℓ qGen := by rw [hℓEW gam]
  have hnonneg_eval : ∀ {d : D} {k : ℤ} (_hk : 0 ≤ k),
      ℓ (exponent d k) = EW ⟨coord d, hQW d⟩ + (k : ℝ) * ℓ sGen := by
    intro d k hk
    calc ℓ (exponent d k) = ℓ (coord d + k • sGen) := by rw [hexp_unfold]
      _ = ℓ (coord d) + (k : ℝ) * ℓ sGen := by rw [map_add, hzsmul_real]
      _ = EW ⟨coord d, hQW d⟩ + (k : ℝ) * ℓ sGen := by rw [hℓEW_apply (coord d) (hQW d)]
  have hbound_core : ∀ (d : D) (k : ℤ), P d k →
      (|k| : ℝ) * m ≤ ℓ (exponent d k) := by
    intro d k hP
    by_cases hk : k < 0
    · obtain ⟨gam, hcoord, hexp⟩ := hneg d k hk hP
      have heval := hneg_eval hk hP gam hcoord hexp
      have hkabs := hkabs_neg hk
      have hle1 : ((-k).toNat : ℝ) * m ≤ ((-k).toNat : ℝ) * ℓ qGen :=
        mul_le_mul_of_nonneg_left hm_le_q (Nat.cast_nonneg _)
      have hle2 : 0 ≤ EW gam := hEWnonneg gam
      rw [hkabs]
      linarith
    · have hk0 : 0 ≤ k := le_of_not_gt hk
      have heval := hnonneg_eval (d := d) hk0
      have hkabs := hkabs_nonneg hk0
      have hle1 : (k : ℝ) * m ≤ (k : ℝ) * ℓ sGen :=
        mul_le_mul_of_nonneg_left hm_le_s (by exact_mod_cast hk0)
      have hle2 : 0 ≤ EW ⟨coord d, hQW d⟩ := hEWnonneg ⟨coord d, hQW d⟩
      rw [hkabs]
      linarith
  refine ⟨hs_pos, hq_pos, hEWpos, ?_, ?_, ?_, ?_⟩
  · intro q n
    rw [hℓ_add_nsmul_s, hℓEW q]
  · intro q n
    rw [hℓ_add_nsmul_q, hℓEW q]
  · intro E
    let K : ℝ := max 0 (E / m)
    let B : ℝ := max 0 (max K (max E (E + K * ℓ sGen))) + 1
    have hK_le_B : K ≤ B := by
      have h1 : K ≤ max K (max E (E + K * ℓ sGen)) := le_max_left _ _
      have h2 : max K (max E (E + K * ℓ sGen)) ≤ max 0 (max K (max E (E + K * ℓ sGen))) := le_max_right _ _
      linarith
    have hE_le_B : E ≤ B := by
      have h1 : E ≤ max E (E + K * ℓ sGen) := le_max_left _ _
      have h2 : max E (E + K * ℓ sGen) ≤ max K (max E (E + K * ℓ sGen)) := le_max_right _ _
      have h3 : max K (max E (E + K * ℓ sGen)) ≤ max 0 (max K (max E (E + K * ℓ sGen))) := le_max_right _ _
      linarith
    have hEadd_le_B : E + K * ℓ sGen ≤ B := by
      have h1 : E + K * ℓ sGen ≤ max E (E + K * ℓ sGen) := le_max_right _ _
      have h2 : max E (E + K * ℓ sGen) ≤ max K (max E (E + K * ℓ sGen)) := le_max_right _ _
      have h3 : max K (max E (E + K * ℓ sGen)) ≤ max 0 (max K (max E (E + K * ℓ sGen))) := le_max_right _ _
      linarith
    refine ⟨B, ?_⟩
    intro d k hP hle
    have hbound : (|k| : ℝ) * m ≤ ℓ (exponent d k) := hbound_core d k hP
    have hmul : (|k| : ℝ) * m ≤ E := le_trans hbound hle
    have hkbound : (|k| : ℝ) ≤ K := by
      by_cases hE : 0 ≤ E
      · exact le_max_of_le_right ((le_div_iff₀ hm_pos).mpr hmul)
      · have hEneg : E < 0 := lt_of_not_ge hE
        have hnonneg : 0 ≤ (|k| : ℝ) * m := mul_nonneg (abs_nonneg _) (le_of_lt hm_pos)
        exfalso
        linarith
    refine ⟨le_trans hkbound hK_le_B, ?_, ?_⟩
    · intro gam hcoord
      by_cases hk : k < 0
      · obtain ⟨gam', hcoord', hexp'⟩ := hneg d k hk hP
        have hgam_eq : gam = gam' := by
          apply Subtype.ext
          have h2 : gam.val + (-k).toNat • yGen = gam'.val + (-k).toNat • yGen := by
            rw [← hcoord, ← hcoord']
          exact add_right_cancel h2
        rw [hgam_eq]
        have heval := hneg_eval hk hP gam' hcoord' hexp'
        have hterm : 0 ≤ ((-k).toNat : ℝ) * ℓ qGen := by positivity
        have hEWle : EW gam' ≤ E := by linarith
        exact le_trans hEWle hE_le_B
      · have hk0 : 0 ≤ k := le_of_not_gt hk
        have heval := hnonneg_eval (d := d) hk0
        have hterm : 0 ≤ (k : ℝ) * ℓ sGen := mul_nonneg (by exact_mod_cast hk0) (le_of_lt hs_pos)
        have hEWle : EW ⟨coord d, hQW d⟩ ≤ E := by linarith
        have hnat0 : (-k).toNat = 0 := by
          have hz : ((-k).toNat : ℤ) = 0 := by omega
          exact_mod_cast hz
        have hcoord0 : coord d = gam.val := by
          simpa [hnat0] using hcoord
        have h2 : gam = ⟨coord d, hQW d⟩ := Subtype.ext hcoord0.symm
        rw [h2]
        exact le_trans hEWle hE_le_B
    · intro q hcoord
      by_cases hk : k < 0
      · obtain ⟨gam, hcoord', hexp'⟩ := hneg d k hk hP
        have heval := hneg_eval hk hP gam hcoord' hexp'
        have hcoord_eval : ℓ (coord d) = EW gam + ((-k).toNat : ℝ) * (ℓ qGen + ℓ sGen) := by
          calc ℓ (coord d) = ℓ (gam.val + (-k).toNat • yGen) := by rw [hcoord']
            _ = ℓ gam.val + ((-k).toNat : ℝ) * ℓ yGen := by
                rw [map_add, map_nsmul]
                simp [nsmul_eq_mul]
            _ = ℓ gam.val + ((-k).toNat : ℝ) * (ℓ qGen + ℓ sGen) := by
                rw [hysum, map_add]
            _ = EW gam + ((-k).toNat : ℝ) * (ℓ qGen + ℓ sGen) := by rw [hℓEW gam]
        have hq_eval : EW q = ℓ (coord d) := by
          rw [← hℓEW q]
          exact congrArg ℓ hcoord.symm
        have hkabs := hkabs_neg hk
        have hbound_k : ((-k).toNat : ℝ) ≤ K := by
          rw [← hkabs]; exact hkbound
        have hterm : ((-k).toNat : ℝ) * ℓ sGen ≤ K * ℓ sGen :=
          mul_le_mul_of_nonneg_right hbound_k (le_of_lt hs_pos)
        have hsum : EW q ≤ E + K * ℓ sGen := by
          rw [hq_eval, hcoord_eval]
          linarith [heval, hle]
        exact le_trans hsum hEadd_le_B
      · have hk0 : 0 ≤ k := le_of_not_gt hk
        have heval := hnonneg_eval (d := d) hk0
        have hq_eval : EW q = EW ⟨coord d, hQW d⟩ := by
          have hnat0 : (-k).toNat = 0 := by
            have hz : ((-k).toNat : ℤ) = 0 := by omega
            exact_mod_cast hz
          have hcoord0 : coord d = q.val := by
            simpa [hnat0] using hcoord
          have hq1 : q = ⟨coord d, hQW d⟩ := Subtype.ext hcoord0.symm
          rw [hq1]
        have hterm : 0 ≤ (k : ℝ) * ℓ sGen := mul_nonneg (by exact_mod_cast hk0) (le_of_lt hs_pos)
        have hEWle : EW q ≤ E := by
          rw [hq_eval]
          linarith
        exact le_trans hEWle hE_le_B
  · intro E
    let K : ℝ := max 0 (E / m)
    have hk_bound : ∀ {d : D} {k : ℤ}, P d k → ℓ (exponent d k) ≤ E →
        (|k| : ℝ) ≤ K := by
      intro d k hP hle
      have hbound : (|k| : ℝ) * m ≤ ℓ (exponent d k) := hbound_core d k hP
      have hmul : (|k| : ℝ) * m ≤ E := le_trans hbound hle
      by_cases hE : 0 ≤ E
      · exact le_max_of_le_right ((le_div_iff₀ hm_pos).mpr hmul)
      · have hEneg : E < 0 := lt_of_not_ge hE
        have hnonneg : 0 ≤ (|k| : ℝ) * m := mul_nonneg (abs_nonneg _) (le_of_lt hm_pos)
        exfalso
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt K
    let Sfin : Set QW := {q : QW | ℓ q.val ≤ E}
    have hSfin : Sfin.Finite := hfinQW E
    let Kfin : Set ℤ := (Finset.Icc (-(N : ℤ)) N : Finset ℤ)
    have hKfin : Kfin.Finite := by
      simpa [Kfin] using (Finset.finite_toSet (Finset.Icc (-(N : ℤ)) N))
    let T : Set (QW × ℤ) := Sfin ×ˢ Kfin
    have hT : T.Finite := hSfin.prod hKfin
    let f : {p : D × ℤ // ℓ (exponent p.1 p.2) ≤ E ∧ P p.1 p.2} → QW × ℤ := fun p =>
      if hk : p.1.2 < 0 then
        (Classical.choose (hneg p.1.1 p.1.2 hk p.2.2), p.1.2)
      else
        (⟨coord p.1.1, hQW p.1.1⟩, p.1.2)
    have hf_mem : ∀ p, f p ∈ T := by
      intro p
      let d := p.1.1
      let k := p.1.2
      have hP : P d k := p.2.2
      have hle : ℓ (exponent d k) ≤ E := p.2.1
      have hkb : (|k| : ℝ) ≤ K := hk_bound hP hle
      have hkKfin : k ∈ Kfin := by
        have hkN : |(k : ℝ)| < (N : ℝ) := lt_of_le_of_lt hkb hN
        have hleN : (k : ℤ) ≤ N := by
          exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_abs_self (k : ℝ)) hkN))
        have hgeN : -(N : ℤ) ≤ k := by
          have h := neg_abs_le (k : ℝ)
          have hlt : -(N : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast (le_of_lt hlt)
        simp [Kfin, hleN, hgeN]
      have hfst : (f p).1 ∈ Sfin := by
        by_cases hk : k < 0
        · have hfp : f p = (Classical.choose (hneg d k hk hP), k) := by
            simp only [f, d, k, dif_pos hk]
          have hfst_eq : (f p).1 = Classical.choose (hneg d k hk hP) := congrArg Prod.fst hfp
          rw [hfst_eq]
          show ℓ (Classical.choose (hneg d k hk hP)).val ≤ E
          have hspec := Classical.choose_spec (hneg d k hk hP)
          have heval := hneg_eval hk hP (Classical.choose (hneg d k hk hP)) hspec.1 hspec.2
          rw [hℓEW (Classical.choose (hneg d k hk hP))]
          have hterm : 0 ≤ ((-k).toNat : ℝ) * ℓ qGen := by positivity
          linarith
        · have hfp : f p = (⟨coord d, hQW d⟩, k) := by
            simp only [f, d, k, dif_neg hk]
          have hfst_eq : (f p).1 = ⟨coord d, hQW d⟩ := congrArg Prod.fst hfp
          rw [hfst_eq]
          show ℓ (coord d) ≤ E
          have hk0 : 0 ≤ k := le_of_not_gt hk
          have heval := hnonneg_eval (d := d) hk0
          have hterm : 0 ≤ (k : ℝ) * ℓ sGen := mul_nonneg (by exact_mod_cast hk0) (le_of_lt hs_pos)
          have h1 : ℓ (coord d) = EW ⟨coord d, hQW d⟩ := hℓEW_apply (coord d) (hQW d)
          linarith
      have hk2 : (f p).2 = k := by
        dsimp [f]
        split_ifs <;> rfl
      exact Set.mem_prod.mpr ⟨hfst, by rw [hk2]; exact hkKfin⟩
    have hf_inj : Function.Injective f := by
      intro p q hpq
      have hk_eq : p.1.2 = q.1.2 := by
        have h2 : (f p).2 = (f q).2 := congrArg (fun z : QW × ℤ => z.2) hpq
        simp only [f] at h2
        split_ifs at h2 <;> simpa using h2
      have hfst_eq : (f p).1 = (f q).1 := congrArg (fun z : QW × ℤ => z.1) hpq
      let d := p.1.1
      let k := p.1.2
      have hpP : P d k := p.2.2
      have hqP : P q.1.1 q.1.2 := q.2.2
      by_cases hk : k < 0
      · have hqk : q.1.2 < 0 := by omega
        have hk_eq_kq : k = q.1.2 := hk_eq
        have hfp : (f p).1 = Classical.choose (hneg d k hk hpP) := by
          have h := congrArg Prod.fst (show f p = (Classical.choose (hneg d k hk hpP), k) by
            simp only [f, d, k, dif_pos hk])
          exact h
        have hfq : (f q).1 = Classical.choose (hneg q.1.1 q.1.2 hqk hqP) := by
          have h := congrArg Prod.fst (show f q = (Classical.choose (hneg q.1.1 q.1.2 hqk hqP), q.1.2) by
            simp only [f, dif_pos hqk])
          exact h
        have hsub : Classical.choose (hneg d k hk hpP) =
            Classical.choose (hneg q.1.1 q.1.2 hqk hqP) := by
          rw [← hfp, hfst_eq, hfq]
        have hspecp := Classical.choose_spec (hneg d k hk hpP)
        have hspecq := Classical.choose_spec (hneg q.1.1 q.1.2 hqk hqP)
        have hcoord_eq : coord d = coord q.1.1 := by
          calc coord d = (Classical.choose (hneg d k hk hpP)).val + (-k).toNat • yGen := hspecp.1
            _ = (Classical.choose (hneg q.1.1 q.1.2 hqk hqP)).val + (-k).toNat • yGen := by
                rw [congrArg Subtype.val hsub]
            _ = (Classical.choose (hneg q.1.1 q.1.2 hqk hqP)).val + (-q.1.2).toNat • yGen := by
                rw [hk_eq_kq]
            _ = coord q.1.1 := hspecq.1.symm
        have hd_eq : d = q.1.1 := hcoord_inj hcoord_eq
        exact Subtype.ext (Prod.ext hd_eq hk_eq)
      · have hqk : ¬ q.1.2 < 0 := by omega
        have hfp : (f p).1 = ⟨coord d, hQW d⟩ := by
          have h := congrArg Prod.fst (show f p = (⟨coord d, hQW d⟩, k) by
            simp only [f, d, k, dif_neg hk])
          exact h
        have hfq : (f q).1 = ⟨coord q.1.1, hQW q.1.1⟩ := by
          have h := congrArg Prod.fst (show f q = (⟨coord q.1.1, hQW q.1.1⟩, q.1.2) by
            simp only [f, dif_neg hqk])
          exact h
        have h3 := hfst_eq
        rw [hfp, hfq] at h3
        have hcoord_eq : coord d = coord q.1.1 := congrArg Subtype.val h3
        have hd_eq : d = q.1.1 := hcoord_inj hcoord_eq
        exact Subtype.ext (Prod.ext hd_eq hk_eq)
    let s : Set (D × ℤ) := {p | ℓ (exponent p.1 p.2) ≤ E ∧ P p.1 p.2}
    let g : D × ℤ → QW × ℤ := fun p =>
      if h : p ∈ s then f ⟨p, h⟩ else (0, 0)
    have hg_maps : Set.MapsTo g s T := by
      intro p hp
      have hg : g p = f ⟨p, hp⟩ := by simp [g, hp]
      rw [hg]
      exact hf_mem ⟨p, hp⟩
    have hg_inj : Set.InjOn g s := by
      intro p hp q hq hpq
      have hp' : g p = f ⟨p, hp⟩ := by simp [g, hp]
      have hq' : g q = f ⟨q, hq⟩ := by simp [g, hq]
      rw [hp', hq'] at hpq
      exact congrArg Subtype.val (hf_inj hpq)
    exact Set.Finite.of_injOn hg_maps hg_inj hT

end HodgeAtoms
