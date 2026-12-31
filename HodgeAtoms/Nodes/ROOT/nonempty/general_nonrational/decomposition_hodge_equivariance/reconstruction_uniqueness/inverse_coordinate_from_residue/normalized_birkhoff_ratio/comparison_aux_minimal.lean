module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

public noncomputable section
open scoped Classical
namespace HodgeAtoms

/-- Given a nonempty weighted support, one can select a letter such that every supported decomposition after translation by the lowest column power consists of that letter, the leading column position, zero curve and no background blocks. The energy is positive with finite sublevels, letter exponents are bounded below at each curve and bulk degree, and origin letters have positive Laurent exponent. -/
theorem comparisonAux_minimal
    {G J Δ : Type} [AddCommGroup G] [Zero Δ]
    (exponent : Δ → G × ℤ) (hex : exponent 0 = 0)
    (η : G × ℤ →+ ℂ)
    (T V : G × ℤ → (J →₀ ℕ) → Prop)
    (D : AddSubmonoid G) (E : G →+ ℝ)
    (hE : ∀ d ∈ D, d ≠ 0 → 0 < E d)
    (hfin : ∀ c : ℝ, {d : G | d ∈ D ∧ E d < c}.Finite)
    (heD : ∀ d, (exponent d).1 ∈ D) (he0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (a : ℤ)
    (hT : ∀ l m, T l m → l.1 ∈ D)
    (hV : ∀ l m, V l m → l.1 ∈ D)
    (hlow : ∀ d m, ∃ k : ℤ, ∀ n, T (d, n) m → k ≤ n)
    (ht0 : ∀ k, T (0, k) 0 → 0 < k)
    (hv0 : ∀ k, V (0, k) 0 → a ≤ k)
    (hne : ∃ l m, η l ≠ 0 ∧ T l m) :
    ∃ l m, η l ≠ 0 ∧ T l m ∧
      ∀ (d : Δ) (ψ φ : (G × ℤ) × (J →₀ ℕ)) (xs : List ((G × ℤ) × (J →₀ ℕ))),
        (exponent d, 0) + ψ + φ + xs.sum = ((l.1, l.2 + a), m) →
        V ψ.1 ψ.2 → η φ.1 ≠ 0 → T φ.1 φ.2 →
        (∀ x ∈ xs, T x.1 x.2) →
        d = 0 ∧ ψ = ((0, a), 0) ∧ φ = (l, m) ∧ xs = [] := by
  classical
  have hnonneg : ∀ {x : G}, x ∈ D → 0 ≤ E x := by
    intro x hx
    by_cases h0 : x = 0
    · subst x
      simp
    · exact le_of_lt (hE x hx h0)
  have sum_fst_fst : ∀ ys : List ((G × ℤ) × (J →₀ ℕ)),
      (ys.sum).1.1 = (ys.map (fun x => x.1.1)).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp [List.sum_cons, ih]
  have sum_fst_snd : ∀ ys : List ((G × ℤ) × (J →₀ ℕ)),
      (ys.sum).1.2 = (ys.map (fun x => x.1.2)).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp [List.sum_cons, ih]
  have sum_snd : ∀ ys : List ((G × ℤ) × (J →₀ ℕ)),
      (ys.sum).2 = (ys.map (fun x => x.2)).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp [List.sum_cons, ih]
  have sum_zero_list : ∀ {M : Type} [AddCommMonoid M] (ys : List M),
      (∀ y ∈ ys, y = 0) → ys.sum = 0 := by
    intro M _ ys h
    induction ys with
    | nil => simp
    | cons y ys ih =>
        have hy : y = 0 := h y (by simp)
        have hys : ∀ z ∈ ys, z = 0 := fun z hz => h z (by simp [hz])
        simp [List.sum_cons, hy, ih hys]
  have sum_eq_zero_real : ∀ ys : List ℝ, (∀ y ∈ ys, 0 ≤ y) → ys.sum = 0 →
      ∀ y ∈ ys, y = 0 := by
    intro ys
    induction ys with
    | nil =>
        intro _ _ y hy
        simp at hy
    | cons y ys ih =>
        intro hnn hsum z hz
        have hy : 0 ≤ y := hnn y (by simp)
        have hysnn : ∀ w ∈ ys, 0 ≤ w := fun w hw => hnn w (by simp [hw])
        have hyssum : 0 ≤ ys.sum := List.sum_nonneg hysnn
        have hyz : y + ys.sum = 0 := by simpa [List.sum_cons] using hsum
        have hy0 : y = 0 := by linarith
        have hys0 : ys.sum = 0 := by linarith
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hy0
        · exact ih hysnn hys0 z hz'
  obtain ⟨lw, mw, hηw, hTw⟩ := hne
  have hDw : lw.1 ∈ D := hT lw mw hTw
  let P : G → Prop := fun d => ∃ l m, l.1 = d ∧ η l ≠ 0 ∧ T l m
  let c0 : ℝ := E lw.1 + 1
  let s : Finset G := (hfin c0).toFinset.filter (fun d => P d)
  have hsw : lw.1 ∈ s := by
    dsimp [s]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨hDw, ?_⟩, ?_⟩
    · dsimp [c0]
      linarith
    · exact ⟨lw, mw, rfl, hηw, hTw⟩
  obtain ⟨d0, hd0s, hd0min⟩ := Finset.exists_min_image s E ⟨lw.1, hsw⟩
  dsimp [s] at hd0s
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hd0s
  obtain ⟨⟨hd0D, hd0Elt⟩, hd0P⟩ := hd0s
  have hEmin : ∀ d, P d → E d0 ≤ E d := by
    intro d hPd
    by_cases hlt : E d < c0
    · have hdD : d ∈ D := by
        rcases hPd with ⟨l, m, hl, -, hTlm⟩
        rw [← hl]
        exact hT l m hTlm
      have hds : d ∈ s := by
        dsimp [s]
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hdD, hlt⟩, hPd⟩
      exact hd0min d hds
    · have hle : c0 ≤ E d := le_of_not_gt hlt
      have hminw : E d0 ≤ E lw.1 := hd0min lw.1 hsw
      dsimp [c0] at hle
      linarith
  let Q : (J →₀ ℕ) → Prop := fun m => ∃ l : G × ℤ, l.1 = d0 ∧ η l ≠ 0 ∧ T l m
  have hmEx : ∃ n : ℕ, ∃ m : J →₀ ℕ, Q m ∧ Finsupp.degree m = n := by
    rcases hd0P with ⟨l, m, hl1, hηl, hTlm⟩
    exact ⟨Finsupp.degree m, m, ⟨l, hl1, hηl, hTlm⟩, rfl⟩
  let n0 : ℕ := Nat.find hmEx
  obtain ⟨m0, hQm0, hm0deg⟩ := Nat.find_spec hmEx
  have hdeg_min : ∀ m, Q m → Finsupp.degree m0 ≤ Finsupp.degree m := by
    intro m hm
    have hle : n0 ≤ Finsupp.degree m := Nat.find_le ⟨m, hm, rfl⟩
    rw [hm0deg]
    exact hle
  rcases hQm0 with ⟨lm0, hlm01, hηlm0, hTlm0⟩
  have hlm0eq : lm0 = (d0, lm0.2) := Prod.ext hlm01 rfl
  rw [hlm0eq] at hηlm0 hTlm0
  obtain ⟨kLow, hkLow⟩ := hlow d0 m0
  let Q2 : ℤ → Prop := fun k => η (d0, k) ≠ 0 ∧ T (d0, k) m0
  let p : ℕ → Prop := fun n => Q2 (kLow + (n : ℤ))
  have hpEx : ∃ n : ℕ, p n := by
    refine ⟨(lm0.2 - kLow).toNat, ?_⟩
    dsimp [p, Q2]
    have hge : kLow ≤ lm0.2 := hkLow lm0.2 hTlm0
    have hcast : (((lm0.2 - kLow).toNat : ℕ) : ℤ) = lm0.2 - kLow :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    have hval : kLow + (((lm0.2 - kLow).toNat : ℕ) : ℤ) = lm0.2 := by
      rw [hcast]
      omega
    rw [hval]
    exact ⟨hηlm0, hTlm0⟩
  let nk : ℕ := Nat.find hpEx
  let k0 : ℤ := kLow + (nk : ℤ)
  have hk0Q2 : Q2 k0 := Nat.find_spec hpEx
  have hk0min : ∀ k, Q2 k → k0 ≤ k := by
    intro k hk
    have hge : kLow ≤ k := hkLow k hk.2
    have hcast : (((k - kLow).toNat : ℕ) : ℤ) = k - kLow :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    have hpn : p (k - kLow).toNat := by
      dsimp [p]
      have hval : kLow + (((k - kLow).toNat : ℕ) : ℤ) = k := by
        rw [hcast]
        omega
      rw [hval]
      exact hk
    have hleNat : nk ≤ (k - kLow).toNat := Nat.find_le hpn
    have hleInt : (nk : ℤ) ≤ (((k - kLow).toNat : ℕ) : ℤ) := by
      exact Int.ofNat_le.mpr hleNat
    dsimp [k0]
    rw [hcast] at hleInt
    omega
  let l : G × ℤ := (d0, k0)
  let m : J →₀ ℕ := m0
  have hlη : η l ≠ 0 := hk0Q2.1
  have hlT : T l m := hk0Q2.2
  refine ⟨l, m, hlη, hlT, ?_⟩
  intro d ψ φ xs hEq hVψ hηφ hTφ hTxs
  dsimp [l, m] at hEq
  have hG : (exponent d).1 + ψ.1.1 + φ.1.1 + (xs.sum).1.1 = d0 := by
    have h := congrArg (fun z : (G × ℤ) × (J →₀ ℕ) => z.1.1) hEq
    simpa [List.sum_cons, add_assoc] using h
  have hEG : E (exponent d).1 + E ψ.1.1 + E φ.1.1 + E (xs.sum).1.1 = E d0 := by
    have h := congrArg E hG
    simpa [map_add, add_assoc] using h
  have hnnExp : 0 ≤ E (exponent d).1 := hnonneg (heD d)
  have hnnψ : 0 ≤ E ψ.1.1 := hnonneg (hV ψ.1 ψ.2 hVψ)
  have hnnφ : 0 ≤ E φ.1.1 := hnonneg (hT φ.1 φ.2 hTφ)
  have hEsum_xs : E (xs.sum).1.1 = (xs.map (fun x => E x.1.1)).sum := by
    calc
      E (xs.sum).1.1 = E (xs.map (fun x => x.1.1)).sum := by rw [sum_fst_fst xs]
      _ = ((xs.map (fun x => x.1.1)).map E).sum := by rw [map_list_sum E]
      _ = (xs.map (fun x => E x.1.1)).sum := by simp [List.map_map, Function.comp_def]
  have hnnxs : 0 ≤ E (xs.sum).1.1 := by
    rw [hEsum_xs]
    exact List.sum_nonneg (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hnonneg (hT x.1 x.2 (hTxs x hx)))
  have hφP : P φ.1.1 := ⟨φ.1, φ.2, rfl, hηφ, hTφ⟩
  have hEminφ : E d0 ≤ E φ.1.1 := hEmin φ.1.1 hφP
  have hExp0 : E (exponent d).1 = 0 := by linarith
  have hEpsi0 : E ψ.1.1 = 0 := by linarith
  have hExs0 : E (xs.sum).1.1 = 0 := by linarith
  have hExpCurve : (exponent d).1 = 0 := by
    by_contra hne0
    have hpos : 0 < E (exponent d).1 := hE _ (heD d) hne0
    linarith
  have hψcurve : ψ.1.1 = 0 := by
    by_contra hne0
    have hpos : 0 < E ψ.1.1 := hE _ (hV ψ.1 ψ.2 hVψ) hne0
    linarith
  have hd0 : d = 0 := he0 d hExpCurve
  have hxcurve : ∀ x ∈ xs, x.1.1 = 0 := by
    intro x hx
    have hzeroE : E x.1.1 = 0 := by
      have hnn_list : ∀ y ∈ xs.map (fun x => E x.1.1), 0 ≤ y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact hnonneg (hT z.1 z.2 (hTxs z hz))
      have hsum_list : (xs.map (fun x => E x.1.1)).sum = 0 := by
        rw [← hEsum_xs]
        exact hExs0
      have hmem_list : E x.1.1 ∈ xs.map (fun x => E x.1.1) :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      exact sum_eq_zero_real (xs.map (fun x => E x.1.1)) hnn_list hsum_list (E x.1.1) hmem_list
    by_contra hne0
    have hpos : 0 < E x.1.1 := hE _ (hT x.1 x.2 (hTxs x hx)) hne0
    linarith
  have hxsCurveSum : (xs.sum).1.1 = 0 := by
    rw [sum_fst_fst xs]
    apply sum_zero_list
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hxcurve x hx
  have hφcurve : φ.1.1 = d0 := by
    rw [hExpCurve, hψcurve, hxsCurveSum] at hG
    simpa using hG
  have hBulk : ψ.2 + φ.2 + (xs.sum).2 = m0 := by
    have h := congrArg (fun z : (G × ℤ) × (J →₀ ℕ) => z.2) hEq
    simpa [List.sum_cons, add_assoc] using h
  have hsumDegEq : (xs.sum).2.degree = (xs.map (fun x => (x.2).degree)).sum := by
    rw [sum_snd xs, map_list_sum (Finsupp.degree : (J →₀ ℕ) →+ ℕ)]
    simp [List.map_map, Function.comp_def]
  have hDegEq : ψ.2.degree + φ.2.degree + (xs.map (fun x => (x.2).degree)).sum = m0.degree := by
    have h := congrArg (fun z : J →₀ ℕ => z.degree) hBulk
    simpa [map_add, add_assoc, hsumDegEq] using h
  have hφQ : Q φ.2 := ⟨φ.1, hφcurve, hηφ, hTφ⟩
  have hmindeg : m0.degree ≤ φ.2.degree := hdeg_min φ.2 hφQ
  have hψdeg0 : ψ.2.degree = 0 := by omega
  have hxsD0 : (xs.map (fun x => (x.2).degree)).sum = 0 := by omega
  have hψbulk : ψ.2 = 0 := (Finsupp.degree_eq_zero_iff ψ.2).mp hψdeg0
  have hxdeg : ∀ x ∈ xs, (x.2).degree = 0 := by
    intro x hx
    have hmem : (x.2).degree ∈ xs.map (fun x => (x.2).degree) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    exact (List.sum_eq_zero_iff_forall_eq_nat.mp hxsD0) _ hmem
  have hxbulk : ∀ x ∈ xs, x.2 = 0 := by
    intro x hx
    exact (Finsupp.degree_eq_zero_iff x.2).mp (hxdeg x hx)
  have hxsbulk0 : (xs.sum).2 = 0 := by
    rw [sum_snd xs]
    apply sum_zero_list
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hxbulk x hx
  have hφbulk : φ.2 = m0 := by
    rw [hψbulk, hxsbulk0] at hBulk
    simpa using hBulk
  have hZ : (exponent d).2 + ψ.1.2 + φ.1.2 + (xs.sum).1.2 = k0 + a := by
    have h := congrArg (fun z : (G × ℤ) × (J →₀ ℕ) => z.1.2) hEq
    simpa [List.sum_cons, add_assoc] using h
  have hexp_d : exponent d = (0 : G × ℤ) := by
    rw [hd0]
    exact hex
  have hExpL : (exponent d).2 = 0 := by
    rw [hexp_d]
    rfl
  have hψ1eq : ψ.1 = (0, ψ.1.2) := Prod.ext hψcurve rfl
  have hφ1eq : φ.1 = (d0, φ.1.2) := Prod.ext hφcurve rfl
  have hψZge : a ≤ ψ.1.2 := by
    have hVψ' : V (0, ψ.1.2) 0 := by
      have h1 : (0, ψ.1.2) = ψ.1 := hψ1eq.symm
      have h2 : (0 : J →₀ ℕ) = ψ.2 := hψbulk.symm
      rw [h1, h2]
      exact hVψ
    exact hv0 ψ.1.2 hVψ'
  have hφZge : k0 ≤ φ.1.2 := by
    refine hk0min φ.1.2 ⟨?_, ?_⟩
    · have h1 : (d0, φ.1.2) = φ.1 := hφ1eq.symm
      rw [h1]
      exact hηφ
    · have h1 : (d0, φ.1.2) = φ.1 := hφ1eq.symm
      have h2 : m0 = φ.2 := hφbulk.symm
      rw [h1, h2]
      exact hTφ
  have hxZpos : ∀ x ∈ xs, 0 < x.1.2 := by
    intro x hx
    have hxeq : x.1 = (0, x.1.2) := Prod.ext (hxcurve x hx) rfl
    have hxTeq : T (0, x.1.2) 0 := by
      have h1 : (0, x.1.2) = x.1 := hxeq.symm
      have h2 : (0 : J →₀ ℕ) = x.2 := (hxbulk x hx).symm
      rw [h1, h2]
      exact hTxs x hx
    exact ht0 x.1.2 hxTeq
  have hZ' : ψ.1.2 + φ.1.2 + (xs.map (fun x => x.1.2)).sum = k0 + a := by
    rw [hExpL, zero_add, sum_fst_snd xs] at hZ
    exact hZ
  have hxsnil : xs = [] := by
    by_contra hne_nil
    have hne_map : xs.map (fun x => x.1.2) ≠ [] := by
      intro h
      apply hne_nil
      cases xs with
      | nil => rfl
      | cons x xs' => simp at h
    have hpos : 0 < (xs.map (fun x => x.1.2)).sum := by
      apply List.sum_pos
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hxZpos x hx
      · exact hne_map
    omega
  have hxsZ0 : (xs.map (fun x => x.1.2)).sum = 0 := by
    rw [hxsnil]
    simp
  rw [hxsZ0, add_zero] at hZ'
  have hψZeq : ψ.1.2 = a := by omega
  have hφZeq : φ.1.2 = k0 := by omega
  refine ⟨hd0, ?_, ?_, hxsnil⟩
  · apply Prod.ext
    · apply Prod.ext
      · exact hψcurve
      · exact hψZeq
    · exact hψbulk
  · apply Prod.ext
    · apply Prod.ext
      · exact hφcurve
      · exact hφZeq
    · exact hφbulk

end HodgeAtoms
