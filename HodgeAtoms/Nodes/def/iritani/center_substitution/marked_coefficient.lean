module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_shift
import Mathlib.Data.Finsupp.Order

public section

open scoped Classical

namespace HodgeAtoms

/-- Extract a marked coefficient before summing the solution. Only the term with
exactly `n` insertions survives, so the index set can be taken before insertion. -/
theorem twistValue_marked_eq_sum {G I D V : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (x : I → TwistSeries T) (w : ℕ → I → TwistSeries T)
    (i₀ : I) (hx : ∀ i, x i * x i₀ = x i₀ * x i)
    (η : TwistSeries T) (hη : ∀ f, f * η = η * f)
    (z : ℤ) (g : G) (n : ℕ)
    (A : (D × (I →₀ ℕ)) × (ℕ × I) → ℂ)
    (hA : ∀ (q : (D × (I →₀ ℕ)) × (ℕ × I)) m, (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2 * η ^ (m : ℕ)).coeff g =
      if m = n then A q else 0)
    (F : Finset ((D × (I →₀ ℕ)) × (ℕ × I))) (hF : ∀ q ∉ F, A q = 0) :
    twistValue E S (Function.update x i₀ (x i₀ + η)) w z g =
      ∑ q ∈ F, if z ≤ (q.2.1 : ℤ) then
        ((((q.1.2 i₀ + n).choose n : ℕ) : ℂ) * A q) •
          S q.2.2 (q.1.1, q.1.2 + Finsupp.single i₀ n) ((q.2.1 : ℤ) - z).toNat else 0 := by
  let Q := (D × (I →₀ ℕ)) × (ℕ × I)
  let e : Q → Q := fun q => ((q.1.1, q.1.2 + Finsupp.single i₀ n), q.2)
  have he : Function.Injective e := by
    rintro ⟨⟨d, P⟩, u⟩ ⟨⟨d', P'⟩, u'⟩ h
    have hd : d = d' := congrArg (fun q : Q => q.1.1) h
    have hp : P + Finsupp.single i₀ n = P' + Finsupp.single i₀ n :=
      congrArg (fun q : Q => q.1.2) h
    have hu : u = u' := congrArg (fun q : Q => q.2) h
    rw [hd, add_right_cancel hp, hu]
  have hc : ∀ q : Q, (E q.1.1 * w q.2.1 q.2.2 *
      superMonomial (Function.update x i₀ (x i₀ + η)) q.1.2).coeff g =
      if n ≤ q.1.2 i₀ then ((q.1.2 i₀).choose n : ℂ) *
        A ((q.1.1, q.1.2 - Finsupp.single i₀ n), q.2) else 0 := by
    intro q
    have hcast : ∀ (X Z : TwistSeries T) (c : ℕ),
        (X * ((c : TwistSeries T) * Z)).coeff g = (c : ℂ) * (X * Z).coeff g := by
      intro X Z c
      rw [← nsmul_eq_mul c Z, mul_smul_comm, ← TwistSeries.coeffHom_apply, map_nsmul,
        TwistSeries.coeffHom_apply, nsmul_eq_mul]
    rw [superMonomial_update_add x i₀ η hx hη, Finset.mul_sum, ← TwistSeries.coeffHom_apply,
      map_sum]
    have hm (m : ℕ) := hA ((q.1.1, q.1.2 - Finsupp.single i₀ m), q.2) m
    dsimp only at hm
    simp only [TwistSeries.coeffHom_apply, hcast]
    simp only [← mul_assoc, hm]
    by_cases hn : n ≤ q.1.2 i₀
    · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr hn)), ite_eq_left rfl]
      intro m _ hmn
      rw [ite_eq_right hmn, mul_zero]
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun m h => ?_
      have hlt := Finset.mem_range.mp h
      rw [ite_eq_right (show m ≠ n by omega), mul_zero]
  have hs : ∀ q ∉ F.image e, (E q.1.1 * w q.2.1 q.2.2 *
      superMonomial (Function.update x i₀ (x i₀ + η)) q.1.2).coeff g = 0 := by
    intro q hq
    rw [hc q]
    split
    · next hn =>
      rw [hF _ (fun h => hq (Finset.mem_image.mpr ⟨_, h, by
        dsimp only [e]
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)]⟩)), mul_zero]
    · rfl
  rw [twistValue_eq_sum _ _ _ _ _ _ _ hs, Finset.sum_image he.injOn]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc (e q)]
  dsimp only [e]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right,
    ite_eq_left (show n ≤ q.1.2 i₀ + n by omega)]

end HodgeAtoms
