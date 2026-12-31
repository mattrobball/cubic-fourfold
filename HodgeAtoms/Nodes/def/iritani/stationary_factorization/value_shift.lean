module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_shift
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- A series of positive rank to the power `m` only has exponents of rank at least `m`. -/
theorem TwistSeries.coeff_mul_pow_eq_zero {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (rk : G →+ ℤ) (hnonneg : ∀ g ∈ T.K, 0 ≤ rk g) (η : TwistSeries T)
    (hη : ∀ g, η.coeff g ≠ 0 → 0 < rk g) (f : TwistSeries T) (m : ℕ) (g : G)
    (hm : rk g < m) : (f * η ^ m).coeff g = 0 := by
  have key : ∀ (m : ℕ) (g : G), (f * η ^ m).coeff g ≠ 0 → (m : ℤ) ≤ rk g := by
    intro m
    induction m with
    | zero =>
      intro g hg
      refine hnonneg g ?_
      by_contra h
      exact hg (TwistSeries.coeff_eq_zero _ g fun h' => h h'.1)
    | succ m ih =>
      intro g hg
      rw [pow_succ, ← mul_assoc] at hg
      obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ g hg
      obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
      have h4 := ih _ h1
      have h5 := hη _ h2
      rw [← h3, map_add]
      push_cast
      omega
  by_contra h
  have := key m g h
  omega

section

variable {G I D V : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] [Finite I] [AddCommGroup V] [Module ℂ V]
    {rk : G →+ ℤ} {E E' : D → TwistSeries T} {x : I → TwistSeries T}
    {w : ℕ → I → TwistSeries T}

/-- Shifting one even coordinate by an even series. Suppose that adding the letter `i₀` to the
fundamental solution acts, in the class `d`, by the scalar `δ d` plus `z⁻¹ N`. Then replacing
`x i₀` by `x i₀ + η` is the same as multiplying the Novikov monomial of `d` by the exponential of
`δ d • η` and the value by the exponential of `η N / z`. -/
theorem twistValue_update_add (h : TwistFinite rk E x w)
    (S : I → D × (I →₀ ℕ) → ℕ → V) (i₀ : I) (hx : ∀ i, x i * x i₀ = x i₀ * x i)
    (η : TwistSeries T) (hηc : ∀ f, f * η = η * f) (hη : ∀ g, η.coeff g ≠ 0 → 0 < rk g)
    (δ : D → ℂ) (N : V →ₗ[ℂ] V)
    (hS : ∀ t d (P : I →₀ ℕ) j, ((P i₀ : ℂ) + 1) • S t (d, P + Finsupp.single i₀ 1) j =
      δ d • S t (d, P) j + if j = 0 then 0 else N (S t (d, P) (j - 1)))
    (hE' : ∀ d g, (E' d).coeff g =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * δ d ^ i) * (E d * η ^ i).coeff g)
    (n : ℤ) (g : G) (M : ℕ) (hM : rk g < M) :
    twistValue E S (Function.update x i₀ (x i₀ + η)) w n g =
      ∑ j ∈ Finset.range M, (j.factorial : ℂ)⁻¹ • (N ^ j)
        (twistValue E' S x (fun k t => w k t * η ^ j) (n + j) g) := by
  obtain ⟨F, hF⟩ := h.exists_finset g
  let Q := (D × (I →₀ ℕ)) × (ℕ × I)
  let W : Q → TwistSeries T := fun q => E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2
  let A : Q → ℕ → ℂ := fun q m => (W q * η ^ m).coeff g
  have hAF : ∀ q ∉ F, ∀ m, A q m = 0 := fun q hq m => hF q hq _
  have hAM : ∀ q m, M ≤ m → A q m = 0 := fun q m hm =>
    TwistSeries.coeff_mul_pow_eq_zero rk h.nonneg η hη (W q) m g (by
      have : (M : ℤ) ≤ m := by exact_mod_cast hm
      omega)
  have hpow : ∀ (m : ℕ) (f : TwistSeries T), f * η ^ m = η ^ m * f := fun m f =>
    (show Commute f η from hηc f).pow_right m
  let c : ℕ → ℂ := fun i => (i.factorial : ℂ)⁻¹
  -- the common value of both sides
  let X : Q → ℕ → ℕ → V := fun q i j => if n + (j : ℤ) ≤ (q.2.1 : ℤ) then
    A q (i + j) • (c i * δ q.1.1 ^ i * c j) • (N ^ j) (S q.2.2 q.1 ((q.2.1 : ℤ) - (n + j)).toNat)
    else 0
  have hX : ∀ q i j, M ≤ i + j → X q i j = 0 := by
    intro q i j hij
    dsimp only [X]
    rw [hAM q _ hij, zero_smul, ite_self]
  -- the right side
  have hR : ∀ j : ℕ, c j • (N ^ j)
      (twistValue E' S x (fun k t => w k t * η ^ j) (n + j) g) =
      ∑ q ∈ F, ∑ i ∈ Finset.range M, X q i j := by
    intro j
    have hcoeff : ∀ q : Q, (E' q.1.1 * (w q.2.1 q.2.2 * η ^ j) * superMonomial x q.1.2).coeff g =
        ∑ i ∈ Finset.range M, (c i * δ q.1.1 ^ i) * A q (i + j) := by
      intro q
      have hfin : ∀ s, (Function.support fun i : ℕ => (E q.1.1 * η ^ i).coeff s).Finite := by
        intro s
        refine (Set.finite_Iio (rk s + 1).toNat).subset fun i hi => ?_
        by_contra hlt
        refine hi (TwistSeries.coeff_mul_pow_eq_zero rk h.nonneg η hη _ i s ?_)
        rw [Set.mem_Iio] at hlt
        omega
      have h1 := TwistSeries.coeff_mul_of_finsum (E' q.1.1)
        (w q.2.1 q.2.2 * η ^ j * superMonomial x q.1.2)
        (fun i : ℕ => c i * δ q.1.1 ^ i) (fun i => E q.1.1 * η ^ i) hfin (hE' q.1.1) g
      rw [mul_assoc, h1]
      have h2 : ∀ i : ℕ, (E q.1.1 * η ^ i * (w q.2.1 q.2.2 * η ^ j * superMonomial x q.1.2)) =
          W q * η ^ (i + j) := by
        intro i
        dsimp only [W]
        rw [mul_assoc (w q.2.1 q.2.2), ← hpow j (superMonomial x q.1.2), pow_add, mul_assoc,
          ← mul_assoc (η ^ i), ← hpow i (w q.2.1 q.2.2), mul_assoc (w q.2.1 q.2.2),
          ← mul_assoc (η ^ i), ← hpow i (superMonomial x q.1.2)]
        simp only [mul_assoc]
      refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).trans
        (Finset.sum_congr rfl fun i _ => by rw [h2 i])
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      refine hi ?_
      show c i * δ q.1.1 ^ i * _ = 0
      rw [h2 i]
      show _ * A q (i + j) = 0
      rw [hAM q _ (by omega), mul_zero]
    rw [twistValue_eq_sum E' S x (fun k t => w k t * η ^ j) (n + j) g F fun q hq => by
        rw [hcoeff q]
        exact Finset.sum_eq_zero fun i _ => by rw [hAF q hq, mul_zero],
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [X]
    by_cases hn : n + (j : ℤ) ≤ (q.2.1 : ℤ)
    · rw [ite_eq_left hn, hcoeff q, map_smul, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left hn, smul_smul, smul_smul]
      congr 1
      ring
    · rw [ite_eq_right hn, map_zero, smul_zero]
      exact (Finset.sum_eq_zero fun i _ => ite_eq_right hn).symm
  -- the left side
  let e : Q × ℕ → Q × ℕ := fun p =>
    (((p.1.1.1, p.1.1.2 + Finsupp.single i₀ p.2), p.1.2), p.2)
  have he : Function.Injective e := by
    rintro ⟨⟨⟨d, P⟩, u⟩, m⟩ ⟨⟨⟨d', P'⟩, u'⟩, m'⟩ hp
    have h1 : m = m' := congrArg Prod.snd hp
    subst h1
    have h2 : d = d' := congrArg (fun p : Q × ℕ => p.1.1.1) hp
    have h3 : P + Finsupp.single i₀ m = P' + Finsupp.single i₀ m :=
      congrArg (fun p : Q × ℕ => p.1.1.2) hp
    have h4 : u = u' := congrArg (fun p : Q × ℕ => p.1.2) hp
    rw [h2, add_right_cancel h3, h4]
  let Y : Q × ℕ → V := fun p => if p.2 ≤ p.1.1.2 i₀ then
    if n ≤ (p.1.2.1 : ℤ) then
      ((((p.1.1.2 i₀).choose p.2 : ℕ) : ℂ) *
        A ((p.1.1.1, p.1.1.2 - Finsupp.single i₀ p.2), p.1.2) p.2) •
        S p.1.2.2 p.1.1 ((p.1.2.1 : ℤ) - n).toNat else 0 else 0
  let F' : Finset Q := (F ×ˢ Finset.range M).image fun p => (e p).1
  have hrec : ∀ p : Q × ℕ, p.2 ≤ p.1.1.2 i₀ →
      e (((p.1.1.1, p.1.1.2 - Finsupp.single i₀ p.2), p.1.2), p.2) = p := by
    rintro ⟨⟨⟨d, P⟩, u⟩, m⟩ hm
    have h1 : P - Finsupp.single i₀ m + Finsupp.single i₀ m = P :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm)
    show (((d, P - Finsupp.single i₀ m + Finsupp.single i₀ m), u), m) = _
    rw [h1]
  have hYsupp : ∀ p, Y p ≠ 0 → p ∈ (F ×ˢ Finset.range M).image e := by
    intro p hp
    have hm : p.2 ≤ p.1.1.2 i₀ := by
      by_contra hm
      exact hp (ite_eq_right hm)
    refine Finset.mem_image.mpr
      ⟨(((p.1.1.1, p.1.1.2 - Finsupp.single i₀ p.2), p.1.2), p.2), ?_, hrec p hm⟩
    have hA : A ((p.1.1.1, p.1.1.2 - Finsupp.single i₀ p.2), p.1.2) p.2 ≠ 0 := by
      intro hA
      refine hp ?_
      dsimp only [Y]
      rw [hA, mul_zero, zero_smul, ite_self, ite_self]
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
    · by_contra hq
      exact hA (hAF _ hq _)
    · by_contra hq
      exact hA (hAM _ _ (not_lt.mp hq))
  have hcoeffL : ∀ q : Q, (E q.1.1 * w q.2.1 q.2.2 *
      superMonomial (Function.update x i₀ (x i₀ + η)) q.1.2).coeff g =
      ∑ m ∈ Finset.range (q.1.2 i₀ + 1), (((q.1.2 i₀).choose m : ℕ) : ℂ) *
        A ((q.1.1, q.1.2 - Finsupp.single i₀ m), q.2) m := by
    have h1 : ∀ (X Z : TwistSeries T) (c : ℕ),
        (X * ((c : TwistSeries T) * Z)).coeff g = (c : ℂ) * (X * Z).coeff g := by
      intro X Z c
      rw [← nsmul_eq_mul c Z, mul_smul_comm, ← TwistSeries.coeffHom_apply, map_nsmul,
        TwistSeries.coeffHom_apply, nsmul_eq_mul]
    intro q
    rw [superMonomial_update_add x i₀ η hx hηc, Finset.mul_sum, ← TwistSeries.coeffHom_apply,
      map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [TwistSeries.coeffHom_apply, h1]
    exact congrArg (fun f : TwistSeries T => (((q.1.2 i₀).choose m : ℕ) : ℂ) * f.coeff g)
      (mul_assoc _ _ _).symm
  have hLterm : ∀ q : Q, (if n ≤ (q.2.1 : ℤ) then
      (E q.1.1 * w q.2.1 q.2.2 *
        superMonomial (Function.update x i₀ (x i₀ + η)) q.1.2).coeff g •
        S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0) = ∑ m ∈ Finset.range M, Y (q, m) := by
    intro q
    have h1 : ∑ m ∈ Finset.range M, Y (q, m) =
        ∑ m ∈ Finset.range (q.1.2 i₀ + 1), Y (q, m) := by
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
      · intro m _ hm
        rw [Finset.mem_range] at hm
        exact ite_eq_right (show ¬ m ≤ q.1.2 i₀ by omega)
      · intro m _ hm
        by_contra h0
        obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (hYsupp _ h0)
        have : p.2 = m := congrArg Prod.snd hpe
        exact hm (this ▸ (Finset.mem_product.mp hp).2)
    rw [h1]
    by_cases hn : n ≤ (q.2.1 : ℤ)
    · rw [ite_eq_left hn, hcoeffL q, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ q.1.2 i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ((ite_eq_left hm').trans (ite_eq_left hn)).symm
    · rw [ite_eq_right hn]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      show (if m ≤ q.1.2 i₀ then (if n ≤ (q.2.1 : ℤ) then _ else (0 : V)) else 0) = 0
      rw [ite_eq_right hn, ite_self]
  have hYe : ∀ (q : Q) (m : ℕ), Y (e (q, m)) =
      ∑ p ∈ Finset.antidiagonal m, X q p.1 p.2 := by
    rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩ m
    have h1 : (P + Finsupp.single i₀ m) i₀ = P i₀ + m := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    have h2 : P + Finsupp.single i₀ m - Finsupp.single i₀ m = P := add_tsub_cancel_right _ _
    show (if m ≤ (P + Finsupp.single i₀ m) i₀ then if n ≤ (k : ℤ) then
      ((((P + Finsupp.single i₀ m) i₀).choose m : ℕ) *
        A ((d, P + Finsupp.single i₀ m - Finsupp.single i₀ m), (k, t)) m : ℂ) •
        S t (d, P + Finsupp.single i₀ m) ((k : ℤ) - n).toNat else 0 else 0) = _
    rw [ite_eq_left (show m ≤ (P + Finsupp.single i₀ m) i₀ by rw [h1]; omega), h1, h2]
    by_cases hn : n ≤ (k : ℤ)
    · rw [ite_eq_left hn, mul_comm, mul_smul,
        choose_smul_add_single (fun P => S t (d, P)) i₀ (δ d) N (hS t d) P m, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      dsimp only [X]
      by_cases hj : p.2 ≤ ((k : ℤ) - n).toNat
      · rw [ite_eq_left hj, ite_eq_left (show n + (p.2 : ℤ) ≤ (k : ℤ) by omega), hpm,
          show ((k : ℤ) - (n + p.2)).toNat = ((k : ℤ) - n).toNat - p.2 by omega]
      · rw [ite_eq_right hj, ite_eq_right (show ¬ n + (p.2 : ℤ) ≤ (k : ℤ) by omega), smul_zero,
          smul_zero]
    · rw [ite_eq_right hn]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      exact ite_eq_right (show ¬ n + (p.2 : ℤ) ≤ (k : ℤ) by omega)
  rw [twistValue_def, finsum_congr hLterm, finsum_eq_sum_of_support_subset (s := F') _ ?_]
  swap
  · intro q hq
    by_contra hq'
    refine hq (Finset.sum_eq_zero fun m _ => ?_)
    by_contra h0
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (hYsupp _ h0)
    exact hq' (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, congrArg Prod.fst hpe⟩))
  rw [← Finset.sum_product', Finset.sum_congr rfl fun j _ => hR j]
  have h3 : ∑ p ∈ F' ×ˢ Finset.range M, Y p = ∑ p ∈ (F ×ˢ Finset.range M).image e, Y p := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p', hp', rfl⟩,
        (Finset.mem_product.mp hp').2⟩
    · intro p _ hp
      by_contra h0
      exact hp (hYsupp p h0)
  rw [h3, Finset.sum_image he.injOn, Finset.sum_product]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_congr rfl fun m _ => hYe q m]
  -- regroup the pairs `(i, j)` by their sum
  let H : ℕ × ℕ → V := fun p => X q p.1 p.2
  have h4 : ∑ m ∈ Finset.range M, ∑ p ∈ Finset.antidiagonal m, H p =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter fun p => p.1 + p.2 < M, H p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M ×ˢ Finset.range M).filter
      fun p => p.1 + p.2 < M) (t := Finset.range M) (g := fun p => p.1 + p.2)
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    rw [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range]
    rw [Finset.mem_range] at hm
    constructor
    · intro hp
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hp⟩
    · exact fun hp => hp.2
  show ∑ m ∈ Finset.range M, ∑ p ∈ Finset.antidiagonal m, H p = _
  have h5 : ∀ p ∈ Finset.range M ×ˢ Finset.range M, H p ≠ 0 → p.1 + p.2 < M := by
    intro p _ hp
    by_contra hlt
    exact hp (hX q p.1 p.2 (by omega))
  rw [h4, Finset.sum_filter_of_ne h5]
  exact (Finset.sum_product _ _ _).trans Finset.sum_comm

end

end HodgeAtoms
