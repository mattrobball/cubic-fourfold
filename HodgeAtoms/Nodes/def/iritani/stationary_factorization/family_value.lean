module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.weight
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.rank_ge
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.value_triangular
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open Polynomial

namespace HodgeAtoms

section

variable {G : Type*} [AddCommMonoid G] (T : TwistData G)

/-- A complex function on the exponents, cut down to the admissible elements, as a series. -/
def TwistSeries.ofFun (F : G → ℂ) : TwistSeries T where
  coeff s := if s ∈ T.K ∧ T.good s then F s else 0
  coeff_eq_zero _ h := ite_eq_right h

theorem TwistSeries.ofFun_coeff (F : G → ℂ) (s : G) :
    (TwistSeries.ofFun T F).coeff s = if s ∈ T.K ∧ T.good s then F s else 0 := by
  rfl

variable {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]

/-- `M(τ)v` for a `z`-free family `τ` and a polynomial family `v` with values in a module with
basis `b`. -/
def familyValue (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → H) (b : Module.Basis I ℂ H)
    (τ : G → H) (v : G → H[X]) (s : G) (z : ℤ) : H :=
  twistValue E S (fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i)
    (fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t) z s

theorem familyValue_def (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → H)
    (b : Module.Basis I ℂ H) (τ : G → H) (v : G → H[X]) (s : G) (z : ℤ) :
    familyValue T E S b τ v s z =
      twistValue E S (fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i)
        (fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t) z s := by
  rfl

/-- The values of a `z`-free family of weight `2` and of a polynomial family of weight `0`: `τ` and
`v` vanish off the admissible elements, `τ g` lies in the piece of degree `2 - wt g` and the
coefficient of `z ^ k` of `v g` in the piece of degree `- wt g - 2 k`. -/
structure FactorPair (Hc : ℤ → Submodule ℂ H) (wt : G →+ ℤ) (c : ℂ) (τ : G → H) (v : G → H[X]) :
    Prop where
  tau_mem : ∀ g, τ g ∈ Hc (2 - wt g)
  v_mem : ∀ g (k : ℕ), (v g).coeff k ∈ Hc (- wt g - 2 * k)
  tau_supp : ∀ g, ¬ (g ∈ T.K ∧ T.good g) → τ g = 0
  v_supp : ∀ g, ¬ (g ∈ T.K ∧ T.good g) → v g = 0
  tau_zero : τ 0 = 0
  v_zero : v 0 = C (c • (1 : H))

/-- The conditions on a fundamental solution `S`, a rank and Novikov monomials `E` under which
`M(τ)v` can be solved for `τ` and `v` rank by rank. -/
structure SolutionData [AddCommMonoid D] [Fintype I] (Hc : ℤ → Submodule ℂ H) (wt rk : G →+ ℤ)
    (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → H) (b : Module.Basis I ℂ H)
    (deg : I → ℤ) (wD : D → ℤ) : Prop where
  rk_pos : ∀ g ∈ T.K, g ≠ 0 → 0 < rk g
  E_zero : E 0 = 1
  E_pos : ∀ d, d ≠ 0 → ∀ g, (E d).coeff g ≠ 0 → 0 < rk g
  E_finite : ∀ g, {d | (E d).coeff g ≠ 0}.Finite
  E_weight : ∀ d g, (E d).coeff g ≠ 0 → wt g = wD d
  S_zero : ∀ t j, S t (0, 0) j = if j = 0 then b t else 0
  S_unit : ∀ i j, ∑ t, b.repr 1 t • S t (0, Finsupp.single i 1) j = if j = 1 then b i else 0
  S_mem : ∀ t d (P : I →₀ ℕ) (j : ℕ),
    S t (d, P) j ∈ Hc (deg t + 2 * j - wD d - P.sum fun i n => (n : ℤ) * (2 - deg i))
  b_mem : ∀ i, b i ∈ Hc (deg i)
  repr_deg : ∀ a, ∀ h ∈ Hc a, ∀ i, b.repr h i ≠ 0 → deg i = a

variable {T}

section

variable [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}

theorem SolutionData.rk_nonneg (h : SolutionData T Hc wt rk E S b deg wD) (g : G) (hg : g ∈ T.K) :
    0 ≤ rk g := by
  by_cases h0 : g = 0
  · rw [h0, map_zero]
  · exact (h.rk_pos g hg h0).le

/-- The finiteness needed to write `M(τ)v`, for any polynomial family `v`. -/
theorem SolutionData.twistFinite (h : SolutionData T Hc wt rk E S b deg wD) (τ : G → H)
    (v : G → H[X]) (hτ : τ 0 = 0) :
    TwistFinite rk E (fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i)
      (fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t) where
  nonneg := h.rk_nonneg
  finite_E := h.E_finite
  pos_x i g hg := by
    rw [TwistSeries.ofFun_coeff] at hg
    have h1 : g ∈ T.K ∧ T.good g := by
      by_contra h1
      exact hg (ite_eq_right h1)
    refine h.rk_pos g h1.1 fun h0 => hg ?_
    rw [h0, hτ, map_zero, Finsupp.zero_apply, ite_self]
  bound_w g := ⟨(v g).natDegree + 1, fun k hk t => by
    rw [TwistSeries.ofFun_coeff, coeff_eq_zero_of_natDegree_lt hk, map_zero, Finsupp.zero_apply,
      ite_self]⟩

/-- `M(τ)v` vanishes at large powers of `z`. -/
theorem familyValue_eventually (h : SolutionData T Hc wt rk E S b deg wD) (τ : G → H)
    (v : G → H[X]) (hτ : τ 0 = 0) (s : G) :
    ∃ M : ℕ, ∀ z : ℤ, (M : ℤ) ≤ z → familyValue T E S b τ v s z = 0 := by
  let x : I → TwistSeries T := fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i
  let w : ℕ → I → TwistSeries T := fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t
  have hfin : TwistFinite rk E x w := h.twistFinite τ v hτ
  obtain ⟨F, hF⟩ := hfin.exists_finset_coeff s
  refine ⟨F.sup (fun q => q.2.1) + 1, fun z hz => ?_⟩
  rw [familyValue_def]
  show twistValue E S x w z s = 0
  rw [twistValue_eq_sum E S x w z s F hF]
  refine Finset.sum_eq_zero fun q hq => ite_eq_right ?_
  have h1 : q.2.1 ≤ F.sup fun q => q.2.1 := Finset.le_sup (f := fun q => q.2.1) hq
  push_cast at hz
  omega

/-- `M(τ)v` is homogeneous of weight `0` if `τ` has weight `2` and `v` has weight `r`. -/
theorem familyValue_mem (h : SolutionData T Hc wt rk E S b deg wD) {τ : G → H} {v : G → H[X]}
    (hτ : ∀ g, τ g ∈ Hc (2 - wt g)) (r : ℤ) (hv : ∀ g (k : ℕ), (v g).coeff k ∈ Hc (r - wt g - 2 * k))
    (s : G) (z : ℤ) : familyValue T E S b τ v s z ∈ Hc (r - wt s - 2 * z) := by
  rw [familyValue_def, twistValue_def]
  refine finsum_induction (· ∈ Hc (r - wt s - 2 * z)) (zero_mem _) (fun _ _ => add_mem) ?_
  rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩
  dsimp only
  by_cases hz : z ≤ (k : ℤ)
  swap
  · rw [ite_eq_right hz]
    exact zero_mem _
  rw [ite_eq_left hz]
  by_cases h0 : (E d * TwistSeries.ofFun T (fun g => b.repr ((v g).coeff k) t) *
      superMonomial (fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i) P).coeff s = 0
  · rw [h0, zero_smul]
    exact zero_mem _
  have hof : ∀ (F : G → ℂ) (g : G), (TwistSeries.ofFun T F).coeff g ≠ 0 → F g ≠ 0 := by
    intro F g hg h1
    rw [TwistSeries.ofFun_coeff, h1, ite_self] at hg
    exact hg rfl
  have h1 : (E d).HasWeight wt (wD d) := (TwistSeries.hasWeight_iff _ _ _).mpr (h.E_weight d)
  have h2 : (TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t).HasWeight wt
      (r - deg t - 2 * k) := by
    rw [TwistSeries.hasWeight_iff]
    intro g hg
    have := h.repr_deg _ _ (hv g k) t (hof _ g hg)
    omega
  have h3 : ∀ i, (TwistSeries.ofFun T fun g => b.repr (τ g) i).HasWeight wt (2 - deg i) := by
    intro i
    rw [TwistSeries.hasWeight_iff]
    intro g hg
    have := h.repr_deg _ _ (hτ g) i (hof _ g hg)
    omega
  have h4 := (TwistSeries.hasWeight_iff _ _ _).mp
    ((h1.mul h2).mul (TwistSeries.HasWeight.superMonomial _ _ h3 P)) s h0
  refine Submodule.smul_mem _ _ ?_
  have h5 := h.S_mem t d P ((k : ℤ) - z).toNat
  have h6 : deg t + 2 * (((k : ℤ) - z).toNat : ℤ) - wD d - (P.sum fun i n => (n : ℤ) * (2 - deg i)) =
      r - wt s - 2 * z := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rwa [h6] at h5

/-- `M(τ)v` vanishes off the admissible elements. -/
theorem familyValue_eq_zero (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → H)
    (b : Module.Basis I ℂ H) (τ : G → H) (v : G → H[X]) (s : G)
    (hs : ¬ (s ∈ T.K ∧ T.good s)) (z : ℤ) : familyValue T E S b τ v s z = 0 := by
  rw [familyValue_def, twistValue_def]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  rw [TwistSeries.coeff_eq_zero _ s hs, zero_smul, ite_self]

private theorem ofFun_sub (F F' : G → ℂ) :
    TwistSeries.ofFun T F' - TwistSeries.ofFun T F = TwistSeries.ofFun T fun g => F' g - F g := by
  refine TwistSeries.ext_of_mem fun g h1 h2 => ?_
  rw [sub_eq_add_neg, TwistSeries.coeff_add, TwistSeries.coeff_neg, TwistSeries.ofFun_coeff,
    TwistSeries.ofFun_coeff, TwistSeries.ofFun_coeff, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩,
    ite_eq_left ⟨h1, h2⟩, sub_eq_add_neg]

/-- The change of `M(τ)v` at an exponent `s ≠ 0` when `τ` and `v` change only at ranks at least
that of `s`. -/
theorem familyValue_triangular (h : SolutionData T Hc wt rk E S b deg wD) (c : ℂ)
    {τ τ' : G → H} {v v' : G → H[X]} (hτ0 : τ 0 = 0) (hτ'0 : τ' 0 = 0)
    (hv0 : v 0 = C (c • (1 : H))) {s : G} (hs : s ≠ 0) (hsK : s ∈ T.K ∧ T.good s)
    (hlt : ∀ g, g ∈ T.K → rk g < rk s → τ' g = τ g ∧ v' g = v g) (z : ℤ) :
    familyValue T E S b τ' v' s z = familyValue T E S b τ v s z +
      if 0 ≤ z then (v' s).coeff z.toNat - (v s).coeff z.toNat
      else if z = -1 then c • (τ' s - τ s) else 0 := by
  have hof : ∀ (F F' : G → ℂ), (∀ g ∈ T.K, rk g < rk s → F' g = F g) →
      (TwistSeries.ofFun T F' - TwistSeries.ofFun T F).RankGE rk (rk s) := by
    intro F F' hF
    rw [ofFun_sub]
    refine TwistSeries.RankGE.of_forall fun g hg => ?_
    by_contra hlt'
    rw [not_le] at hlt'
    rw [TwistSeries.ofFun_coeff] at hg
    have h1 : g ∈ T.K ∧ T.good g := by
      by_contra h1
      exact hg (ite_eq_right h1)
    refine hg ?_
    rw [hF g h1.1 hlt', sub_self, ite_self]
  have hcs : ∀ (F F' : G → ℂ), (TwistSeries.ofFun T F' - TwistSeries.ofFun T F).coeff s =
      F' s - F s := by
    intro F F'
    rw [ofFun_sub, TwistSeries.ofFun_coeff, ite_eq_left hsK]
  have hbasis : ∀ y y' : H, ∑ t, (b.repr y' t - b.repr y t) • b t = y' - y := by
    intro y y'
    rw [← b.sum_repr (y' - y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sub, Finsupp.sub_apply]
  rw [familyValue_def, familyValue_def,
    twistValue_triangular h.rk_pos h.E_zero
      (fun d hd => TwistSeries.RankGE.of_forall fun g hg => h.E_pos d hd g hg)
      (h.twistFinite τ v hτ0) (h.twistFinite τ' v' hτ'0) S b (fun t => b.repr 1 t) c h.S_zero
      h.S_unit ?_ hs (fun i => hof _ _ fun g hg hr => by rw [(hlt g hg hr).1])
      (fun k t => hof _ _ fun g hg hr => by rw [(hlt g hg hr).2]) z]
  · congr 1
    simp only [hcs, hbasis]
  · intro k t
    rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨T.K.zero_mem, T.good_zero⟩, hv0, coeff_C]
    split_ifs
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [map_zero, Finsupp.zero_apply]

end

end

end HodgeAtoms
