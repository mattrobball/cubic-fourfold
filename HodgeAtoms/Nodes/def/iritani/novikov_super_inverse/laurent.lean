module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Complex.Basic

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- Laurent series whose exponents `k` satisfy `-2k = m` form additive subgroups, compatible
with multiplication. -/
theorem laurentSeries_grading_exists : ∃ G : ℤ → AddSubgroup (LaurentSeries ℂ),
    (∀ m x, x ∈ G m ↔ ∀ k : ℤ, x.coeff k ≠ 0 → -2 * k = m) ∧ 1 ∈ G 0 ∧
      ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
  classical
  refine ⟨fun m =>
    { carrier := {x | ∀ k : ℤ, x.coeff k ≠ 0 → -2 * k = m}
      zero_mem' := fun k hk => absurd rfl hk
      add_mem' := fun {x y} hx hy k hk => ?_
      neg_mem' := fun {x} hx k hk => hx k fun h => hk (by
        rw [HahnSeries.coeff_neg, h, neg_zero]) }, fun _ _ => Iff.rfl, ?_, ?_⟩
  · by_cases h : x.coeff k = 0
    · exact hy k fun h1 => hk (by rw [HahnSeries.coeff_add, h, h1, add_zero])
    · exact hx k h
  · intro k hk
    by_cases h : k = 0
    · rw [h, mul_zero]
    · exact absurd (HahnSeries.coeff_one.trans (ite_eq_right h)) hk
  · intro i j a b ha hb k hk
    rw [HahnSeries.coeff_mul] at hk
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 := ha p.1 (left_ne_zero_of_mul hne)
    have h2 := hb p.2 (right_ne_zero_of_mul hne)
    have h3 := (Finset.mem_addAntidiagonal.mp hp).2.2
    rw [← h3, mul_add, h1, h2]

/-- **Inverse of a homogeneous coordinate change with Laurent coefficients.** Let `T` be a finite
family of Novikov super series over `ℂ((w))`, `w` of degree `-2`, that starts with the variables
and is homogeneous of the degrees of the variables, whose parities are the parities of these
degrees. Then `T` has an inverse under substitution. It is already unique as a right inverse,
substitution of it is defined on every series, and it is homogeneous, as is every substitution
of it into a homogeneous series. -/
theorem novikovSuper_exists_homogeneous_inverse {D K : Type} [AddCommMonoid D] [LinearOrder K]
    [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (gr : D →+ ℤ) (hgr : ∀ d, Even (gr d)) (wK : K → ℤ) (hwK : ∀ a, ((wK a : ℤ) : ZMod 2) = par a)
    {T : K → 𝓡[par, energy, LaurentSeries ℂ, D]}
    (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (hTd : ∀ (a : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
      gr d - 2 * k + n.sum (fun α e => (e : ℤ) * wK α) ≠ wK a →
        (((T a).coeff d).coeff n).coeff k = 0) :
    ∃ V : K → 𝓡[par, energy, LaurentSeries ℂ, D],
      (∀ a, NovikovSuperSubstitution par energy V (T a)
          (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id _ _) a)) ∧
        NovikovSuperSubstitution par energy T (V a)
          (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id _ _) a))) ∧
      (∀ V' : K → 𝓡[par, energy, LaurentSeries ℂ, D],
        (∀ a, NovikovSuperSubstitution par energy T (V' a)
          (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id _ _) a))) → V' = V) ∧
      (∀ a, ((V a).coeff 0).coeff 0 = 0) ∧
      (∀ f, ∃ out, NovikovSuperSubstitution par energy V f out) ∧
      (∀ (a : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
        gr d - 2 * k + n.sum (fun α e => (e : ℤ) * wK α) ≠ wK a →
          (((V a).coeff d).coeff n).coeff k = 0) ∧
      ∀ (δ : ℤ) (f out : 𝓡[par, energy, LaurentSeries ℂ, D]),
        (∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
          gr d - 2 * k + n.sum (fun α e => (e : ℤ) * wK α) ≠ δ →
            ((f.coeff d).coeff n).coeff k = 0) →
        NovikovSuperSubstitution par energy V f out →
        ∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
          gr d - 2 * k + n.sum (fun α e => (e : ℤ) * wK α) ≠ δ →
            ((out.coeff d).coeff n).coeff k = 0 := by
  classical
  obtain ⟨G, hGm, h1, hG⟩ := laurentSeries_grading_exists
  let wt : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun n => n.sum fun α e => (e : ℤ) * wK α
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let deg : D × (K →₀ ℕ) →+ ℤ := gr.coprod wt
  have hdeg (d : D) (n : K →₀ ℕ) : deg (d, n) = gr d + n.sum (fun α e => (e : ℤ) * wK α) := rfl
  have hda (a : K) : deg (0, Finsupp.single a 1) = wK a := by
    rw [hdeg, map_zero, zero_add, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]),
      Nat.cast_one, one_mul]
  have hiff (x : 𝓡[par, energy, LaurentSeries ℂ, D]) (δ : ℤ) :
      (∀ (d : D) (n : K →₀ ℕ) (k : ℤ), gr d - 2 * k + n.sum (fun α e => (e : ℤ) * wK α) ≠ δ →
        ((x.coeff d).coeff n).coeff k = 0) ↔
      ∀ d n, (x.coeff d).coeff n ∈ G (δ - deg (d, n)) := by
    refine forall_congr' fun d => forall_congr' fun n => ?_
    rw [hGm, hdeg]
    refine forall_congr' fun k => ⟨fun h hk => ?_, fun h hk => ?_⟩
    · have h3 := not_imp_comm.mp h hk
      linarith
    · by_contra h3
      have h4 := h h3
      exact hk (by linarith)
  have hTG (a : K) := (hiff (T a) (wK a)).mp (hTd a)
  have hTp (a : K) (d : D) (n : K →₀ ℕ) (hne : ((T a).coeff d).coeff n ≠ 0) :
      (oddDegree par n : ZMod 2) = par a := by
    obtain ⟨k, hk⟩ : ∃ k, (((T a).coeff d).coeff n).coeff k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (HahnSeries.ext (funext hc))
    have h3 := not_imp_comm.mp (hTd a d n k) hk
    have h4 := congrArg (Int.cast : ℤ → ZMod 2) h3
    obtain ⟨m, hm⟩ := hgr d
    have h5 : ((n.sum fun α e => (e : ℤ) * wK α : ℤ) : ZMod 2) = (oddDegree par n : ZMod 2) := by
      rw [oddDegree_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Int.cast_mul, hwK, Int.cast_natCast]
      have h6 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h6 (par α) with h | h <;> simp [h]
    have h7 : (2 : ZMod 2) = 0 := by decide
    rw [hm, hwK, Int.cast_add, h5, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h7,
      zero_mul, sub_zero, ← two_mul, h7, zero_mul, zero_add] at h4
    exact h4
  obtain ⟨V, hV0, -, hVT, hTV⟩ := novikovSuper_exists_inverse hpos hfin (fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h3 := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h3))) hT hT1 hTp
  have hVG (a : K) (d : D) (n : K →₀ ℕ) : ((V a).coeff d).coeff n ∈ G (wK a - deg (d, n)) := by
    refine novikovSuperSubstitution_homogeneous_of_out hpos hfin hG deg h1 hT hT1
      (fun a d n => (hda a).symm ▸ hTG a d n) (fun d n => ?_) (hTV a) d n
    rw [SuperMvPowerSeries.X_def, ← hda a]
    exact novikovSuper_homogeneous_single deg h1 0 (Finsupp.single a 1) d n
  refine ⟨V, fun a => ⟨hVT a, hTV a⟩, fun V' hV' => funext fun a =>
    novikovSuperSubstitution_injective hpos hfin hT hT1 (hV' a) (hTV a), hV0,
    novikovSuperSubstitution_exists hpos hfin V hV0, fun a => (hiff _ _).mpr (hVG a),
    fun δ f out hf hout => (hiff out δ).mpr ?_⟩
  exact novikovSuperSubstitution_homogeneous hpos hfin hG deg h1 hV0
    (fun a d n => (hda a).symm ▸ hVG a d n) ((hiff f δ).mp hf) hout

end HodgeAtoms
