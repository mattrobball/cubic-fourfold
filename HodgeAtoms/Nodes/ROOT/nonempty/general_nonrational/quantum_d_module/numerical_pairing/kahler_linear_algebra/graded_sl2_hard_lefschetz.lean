module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.graded_raise_iterate
public import TauCeti.Algebra.Lie.Sl2.Associative
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HodgeAtoms

/-- The raising iterate of a graded `sl₂` action is bijective between opposite weights.

The weight on `M p` is `p - n`. In degrees 0 and 1 the commutator relation is
`F 0 (E 0 x) = n • x` and `F 1 (E 1 x) = (n - 1) • x`, respectively. The iterate has
target degree `n - k + 2 * k = n + k` when `k ≤ n`. -/
@[blueprint "graded_sl2_hard_lefschetz"]
theorem gradedSl2_hardLefschetz {K : Type*} [Field K] [CharZero K]
    {M : ℕ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
    [∀ p, FiniteDimensional K (M p)] (n : ℕ)
    (E : ∀ p, M p →ₗ[K] M (p + 2)) (F : ∀ p, M (p + 2) →ₗ[K] M p)
    (hvan : ∀ p, 2 * n < p → ∀ x : M p, x = 0)
    (h0 : ∀ x : M 0, F 0 (E 0 x) = (n : K) • x)
    (h1 : ∀ x : M 1, F 1 (E 1 x) = ((n : K) - 1) • x)
    (h2 : ∀ p (x : M (p + 2)),
      E p (F p x) - F (p + 2) (E (p + 2) x) = ((p : K) + 2 - n) • x)
    (k : ℕ) (hk : k ≤ n) :
    Function.Bijective (gradedRaiseIterate E k (n - k)) := by
  classical
  -- the total space and the three operators
  let Eh : Module.End K (∀ p, M p) := LinearMap.pi fun p =>
    match p with
    | 0 => 0
    | 1 => 0
    | q + 2 => (E q).comp (LinearMap.proj q)
  let Fh : Module.End K (∀ p, M p) := LinearMap.pi fun p => (F p).comp (LinearMap.proj (p + 2))
  let Hh : Module.End K (∀ p, M p) := LinearMap.pi fun p => (((p : K) - n) • LinearMap.proj p)
  have hE0 : ∀ x : ∀ p, M p, Eh x 0 = 0 := fun x => rfl
  have hE1 : ∀ x : ∀ p, M p, Eh x 1 = 0 := fun x => rfl
  have hE2 : ∀ (x : ∀ p, M p) q, Eh x (q + 2) = E q (x q) := fun x q => rfl
  have hF : ∀ (x : ∀ p, M p) p, Fh x p = F p (x (p + 2)) := fun x p => rfl
  have hH : ∀ (x : ∀ p, M p) p, Hh x p = ((p : K) - n) • x p := fun x p => rfl
  clear_value Eh Fh Hh
  have hEF : Eh * Fh - Fh * Eh = Hh := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, hF, hH]
    match p with
    | 0 => simp [hE0, hE2, h0]
    | 1 => simp [hE1, hE2, h1]; module
    | q + 2 =>
      rw [hE2, hE2, hF, h2 q (x (q + 2))]
      push_cast
      ring_nf
  have hHE : Hh * Eh - Eh * Hh = 2 • Eh := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, hH,
      LinearMap.smul_apply, Pi.smul_apply]
    match p with
    | 0 => simp [hE0]
    | 1 => simp [hE1]
    | q + 2 =>
      rw [hE2, hE2, hH, map_smul]
      push_cast
      module
  have hHF : Hh * Fh - Fh * Hh = -(2 • Fh) := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, hH, hF,
      LinearMap.smul_apply, Pi.smul_apply, map_smul, LinearMap.neg_apply, Pi.neg_apply]
    push_cast
    module
  -- core: a weight `-k` vector killed by `E ^ k` is zero, when the lowering operator is nilpotent
  have core : ∀ (A B C : Module.End K (∀ p, M p)), A * B - B * A = C → C * A - A * C = 2 • A →
      C * B - B * C = -(2 • B) → ∀ N : ℕ, ∀ (k : ℕ) (x : ∀ p, M p), (B ^ N) x = 0 →
      C x = -((k : K) • x) → (A ^ k) x = 0 → x = 0 := by
    intro A B C hAB hCA hCB N
    induction N with
    | zero => intro k x hx _ _; simpa using hx
    | succ N ih =>
      intro k x hx hCx hAk
      have hfe (m : ℕ) (z : ∀ p, M p) : B ((A ^ (m + 1)) z) =
          (A ^ (m + 1)) (B z) - ((m : K) + 1) • (A ^ m) (C z + (m : K) • z) := by
        have := congrArg (fun T : Module.End K (∀ p, M p) => T z)
          (TauCeti.Sl2.f_mul_e_pow_succ (E := A) (F := B) (H := C) hAB hCA m)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.add_apply, natCast_apply_eq_smul, map_add, map_nsmul] at this
        rw [this, map_add, map_smul]
        module
      have hAk1 : (A ^ (k + 1)) x = 0 := by
        rw [pow_succ', mul_apply_eq_comp, hAk, map_zero]
      have hAy : (A ^ (k + 1)) (B x) = 0 := by
        have h := hfe k x
        rw [hAk1, map_zero, hCx, neg_add_cancel, map_zero, smul_zero, sub_zero] at h
        exact h.symm
      have hCy : C (B x) = -(((k + 2 : ℕ) : K) • B x) := by
        have := congrArg (fun T : Module.End K (∀ p, M p) => T x) hCB
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
          LinearMap.smul_apply, hCx, map_neg, map_smul] at this
        rw [sub_eq_iff_eq_add] at this
        rw [this]
        push_cast
        rw [add_smul, ofNat_smul_eq_nsmul (R := K)]
        abel
      have hBN : (B ^ N) (B x) = 0 := by
        rw [← mul_apply_eq_comp, ← pow_succ]; exact hx
      have hy : B x = 0 := ih (k + 2) (B x) hBN hCy (by
        rw [pow_succ', mul_apply_eq_comp, hAy, map_zero])
      have step : ∀ m, m < k → (A ^ (m + 1)) x = 0 → (A ^ m) x = 0 := by
        intro m hm h
        have h' := hfe m x
        rw [h, map_zero, hy, map_zero, zero_sub, hCx, eq_comm, neg_eq_zero] at h'
        have hc : (-(k : K) + m) • x = -(k : K) • x + (m : K) • x := add_smul _ _ _
        rw [← neg_smul, ← hc, map_smul, smul_smul] at h'
        have hne : ((m : K) + 1) * (-(k : K) + m) ≠ 0 := by
          refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) ?_
          rw [neg_add_eq_sub, sub_ne_zero]
          exact_mod_cast hm.ne
        exact (smul_eq_zero.mp h').resolve_left hne
      have down : ∀ j, j ≤ k → (A ^ (k - j)) x = 0 := by
        intro j
        induction j with
        | zero => intro _; simpa using hAk
        | succ j ihj =>
          intro hj
          have := ihj (by omega)
          have hk' : k - j = (k - (j + 1)) + 1 := by omega
          rw [hk'] at this
          exact step _ (by omega) this
      simpa using down k le_rfl
  -- nilpotency of the two operators
  have hFnil : ∀ m (x : ∀ p, M p) p, 2 * n < p + 2 * m → (Fh ^ m) x p = 0 := by
    intro m
    induction m with
    | zero => intro x p hp; exact hvan p (by omega) _
    | succ m ih =>
      intro x p hp
      rw [pow_succ', mul_apply_eq_comp, hF, ih x (p + 2) (by omega), map_zero]
  have hEnil : ∀ m (x : ∀ p, M p) p, (p < 2 * m ∨ 2 * n < p) → (Eh ^ m) x p = 0 := by
    intro m
    induction m with
    | zero =>
      intro x p hp
      rcases hp with hp | hp
      · omega
      · exact hvan p hp _
    | succ m ih =>
      intro x p hp
      rw [pow_succ', mul_apply_eq_comp]
      match p, hp with
      | 0, _ => exact hE0 _
      | 1, _ => exact hE1 _
      | q + 2, hp =>
        rcases hp with hp | hp
        · rw [hE2, ih x q (Or.inl (by omega)), map_zero]
        · exact hvan _ hp _
  have hFzero : (Fh ^ (n + 1)) = 0 :=
    LinearMap.ext fun x => funext fun p => hFnil (n + 1) x p (by omega)
  have hEzero : (Eh ^ (n + 1)) = 0 :=
    LinearMap.ext fun x => funext fun p => hEnil (n + 1) x p (by omega)
  -- raising a vector concentrated in one degree
  have hEsingle : ∀ q (y : M q), Eh (Pi.single q y) = Pi.single (q + 2) (E q y) := by
    intro q y
    funext r
    match r with
    | 0 => rw [hE0]; simp
    | 1 => rw [hE1]; simp
    | s + 2 =>
      rw [hE2]
      by_cases hs : s = q
      · subst hs; simp
      · rw [Pi.single_eq_of_ne hs, map_zero, Pi.single_eq_of_ne (by omega)]
  have hiter : ∀ j p (y : M p),
      (Eh ^ j) (Pi.single p y) = Pi.single (p + 2 * j) (gradedRaiseIterate E j p y) := by
    intro j
    induction j with
    | zero => intro p y; rfl
    | succ j ih =>
      intro p y
      rw [pow_succ', mul_apply_eq_comp, ih, hEsingle]
      rfl
  have hHsingle : ∀ q (y : M q), Hh (Pi.single q y) = (((q : K) - n)) • Pi.single q y := by
    intro q y
    funext r
    rw [hH]
    by_cases hr : r = q
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  -- the raising iterate is injective
  have hinj : Function.Injective (gradedRaiseIterate E k (n - k)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h := core Eh Fh Hh hEF hHE hHF (n + 1) k (Pi.single (n - k) y)
      (by rw [hFzero]; rfl)
      (by rw [hHsingle, ← neg_smul]; congr 1; push_cast [hk]; ring)
      (by rw [hiter, hy, Pi.single_zero])
    simpa using congrFun h (n - k)
  -- the lowering iterate back is injective
  let φ : M (n - k + 2 * k) →ₗ[K] M (n - k) :=
    (LinearMap.proj (n - k)) ∘ₗ (Fh ^ k) ∘ₗ LinearMap.single K M (n - k + 2 * k)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    set z := (Fh ^ k) (Pi.single (n - k + 2 * k) y) with hz
    have hHy : Hh (Pi.single (n - k + 2 * k) y) = (k : K) • Pi.single (n - k + 2 * k) y := by
      rw [hHsingle]; congr 1; push_cast [hk]; ring
    have hHFpow : ∀ (m : ℕ) (v : ∀ p, M p) (μ : K), Hh v = μ • v →
        Hh ((Fh ^ m) v) = (μ - 2 * m) • (Fh ^ m) v := by
      intro m
      induction m with
      | zero => intro v μ hv; simpa using hv
      | succ m ih =>
        intro v μ hv
        have hc := congrArg (fun T : Module.End K (∀ p, M p) => T ((Fh ^ m) v)) hHF
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
          LinearMap.smul_apply, ih v μ hv, map_smul] at hc
        rw [pow_succ', mul_apply_eq_comp, sub_eq_iff_eq_add] at *
        rw [hc]
        push_cast
        module
    have hHz : Hh z = -((k : K) • z) := by
      rw [hz, hHFpow k _ _ hHy]
      module
    have hz0 : z = 0 := by
      funext p
      by_cases hp : p = n - k
      · subst hp; exact hy
      · have h := congrFun hHz p
        rw [hH] at h
        have hne : ((p : K) - n + k) ≠ 0 := by
          intro h0
          apply hp
          have : (p : K) + k = n := by rw [← sub_eq_zero, ← h0]; ring
          have : p + k = n := by exact_mod_cast this
          omega
        have : ((p : K) - n + k) • z p = 0 := by
          rw [add_smul, h]; simp
        exact (smul_eq_zero.mp this).resolve_left hne
    have hHF' : (-Hh) * Fh - Fh * (-Hh) = 2 • Fh := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun T : Module.End K (∀ p, M p) => T x) hHF
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
        LinearMap.smul_apply] at this ⊢
      rw [← neg_neg (2 • Fh x), ← this]; abel
    have hHE' : (-Hh) * Eh - Eh * (-Hh) = -(2 • Eh) := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun T : Module.End K (∀ p, M p) => T x) hHE
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
        LinearMap.smul_apply] at this ⊢
      rw [← this]; abel
    have h := core Fh Eh (-Hh) (by rw [← hEF, neg_sub])
      hHF'
      hHE'
      (n + 1) k (Pi.single (n - k + 2 * k) y) (by rw [hEzero]; rfl)
      (by rw [LinearMap.neg_apply, hHy]) (by rw [← hz, hz0])
    simpa using congrFun h (n - k + 2 * k)
  have hdim : Module.finrank K (M (n - k)) = Module.finrank K (M (n - k + 2 * k)) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (LinearMap.finrank_le_finrank_of_injective hφ)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end HodgeAtoms
