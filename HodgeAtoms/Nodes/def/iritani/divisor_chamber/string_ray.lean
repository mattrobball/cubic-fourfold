module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.value_shift
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms

/-- In a twisted series ring the string shift by a central monomial acts on
the fundamental solution value by the ray exponential. -/
theorem twistValue_string_ray {G J I D V : Type} [AddCommGroup G] [LinearOrder J]
    [LinearOrder I] [Finite I] [AddCommGroup V] [Module ℂ V]
    {T : TwistData (G × (J →₀ ℕ))} {rk : (G × (J →₀ ℕ)) →+ ℤ}
    {E : D → TwistSeries T} {x : I → TwistSeries T} {w : ℕ → I → TwistSeries T}
    (h : TwistFinite rk E x w)
    (S : I → D × (I →₀ ℕ) → ℕ → V) (u : I) (hx : ∀ i, x i * x u = x u * x i)
    (s : G) (hs : (s,0) ∈ T.K) (hp : 0 < rk (s,0))
    (hl : ∀ p, T.sgn (s,0) p = 1) (hr : ∀ p, T.sgn p (s,0) = 1)
    (hg : ∀ p, T.good p → T.good (p + (s,0)))
    (η : TwistSeries T) (hη : ∀ p, η.coeff p = if p = (s,0) then 1 else 0)
    (hS : ∀ t d (P : I →₀ ℕ) j, ((P u : ℂ) + 1) • S t (d, P + Finsupp.single u 1) j =
      if j = 0 then 0 else S t (d, P) (j - 1))
    (l : G) (m : J →₀ ℕ) (z : ℤ) :
    twistValue E S (Function.update x u (x u + η)) w z (l,m) =
      ∑ᶠ j : ℕ, (j.factorial : ℂ)⁻¹ • twistValue E S x w (z+j) (l-j•s,m) := by
  have hηc (f : TwistSeries T) : f * η = η * f := by
    rw [← one_smul ℂ (η * f)]
    apply TwistSeries.mul_eq_smul_mul
    intro p q _ hq _
    rw [hη] at hq
    have he : q = (s,0) := by by_contra hn; exact hq (if_neg hn)
    rw [he,hl,hr,one_mul]
  have hpos (p) (h : η.coeff p ≠ 0) : 0 < rk p := by
    rw [hη] at h
    by_cases he : p = (s,0)
    · exact he.symm ▸ hp
    · exact (h (if_neg he)).elim
  have shift (f : TwistSeries T) (a : G) :
      (f * η).coeff (a,m) = f.coeff (a-s,m) := by
    have add : (a-s,m) + (s,(0 : J →₀ ℕ)) = (a,m) := by simp
    by_cases H : (a,m) ∈ T.K ∧ T.good (a,m)
    · rw [TwistSeries.coeff_mul _ _ H, Finset.sum_eq_single ((a-s,m),(s,0))]
      · rw [hr,hη,if_pos rfl,one_mul,mul_one]
      · intro q hq hne
        have h2 : q.2 ≠ (s,0) := by
          intro he
          apply hne
          apply Prod.ext _ he
          have eq := ((T.mem_anti _ _).mp hq).2.2
          rw [he] at eq
          exact add_right_cancel (eq.trans add.symm)
        rw [hη,if_neg h2,mul_zero]
      · intro hn
        rw [f.coeff_eq_zero _ (fun h => hn ((T.mem_anti _ _).mpr ⟨h.1,hs,add⟩)), mul_zero, zero_mul]
    · rw [TwistSeries.coeff_eq_zero _ _ H, f.coeff_eq_zero _ (fun h =>
        H (add ▸ And.intro (T.K.add_mem h.1 hs) (hg _ h.2)))]
  have powShift (f : TwistSeries T) (j : ℕ) (a : G) :
      (f * η ^ j).coeff (a,m) = f.coeff (a-j•s,m) := by
    induction j generalizing a with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, shift, ih, succ_nsmul, add_comm (j • s), sub_add_eq_sub_sub]
  let M := (rk (l,m)).toNat + 1
  have hM : rk (l,m) < M := by unfold M; omega
  have hu := twistValue_update_add (E' := E) h S u hx η hηc hpos (fun _ => 0)
    (1 : Module.End ℂ V) (by simpa using hS)
    (by
      intro d g
      rw [finsum_eq_single _ 0]
      · simp
      · intro j hj
        simp [zero_pow hj]) z (l,m) M hM
  have hj (j : ℕ) :
      twistValue E S x (fun k t => w k t * η ^ j) (z+j) (l,m) =
      twistValue E S x w (z+j) (l-j•s,m) := by
    rw [twistValue_def,twistValue_def]
    apply finsum_congr
    intro q
    have comm : η ^ j * superMonomial x q.1.2 = superMonomial x q.1.2 * η ^ j :=
      (show Commute (superMonomial x q.1.2) η from hηc _).pow_right j |>.symm
    rw [← mul_assoc, mul_assoc _ (η ^ j), comm, ← mul_assoc, powShift]
  rw [hu, finsum_eq_sum_of_support_subset _ (s := Finset.range M)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, Module.End.one_apply, hj]
  · intro j hmem
    apply Finset.mem_range.mpr
    by_contra hlt
    have hbound : rk (l,m) < j := by omega
    have hout : twistValue E S x w (z+j) (l-j•s,m) = 0 := by
      rw [twistValue_def]
      apply finsum_eq_zero_of_forall_eq_zero
      intro q
      rw [← powShift _ j l, TwistSeries.coeff_mul_pow_eq_zero rk h.nonneg η hpos _ _ _ hbound,
        zero_smul, ite_self]
    exact hmem (by simp only [hout, smul_zero])

end HodgeAtoms
