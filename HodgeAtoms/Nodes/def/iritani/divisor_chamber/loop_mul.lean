module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.value_operations
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic
public section
namespace HodgeAtoms
open scoped Classical
/-- Multiplication of a regular input by a power series with central coefficients
commutes with the solution operator at any locally finite coefficient. -/
theorem twistValue_loop_mul {G I D V : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] [Finite I] [AddCommGroup V] [Module ℂ V]
    {rk : G →+ ℤ} {E : D → TwistSeries T} {x : I → TwistSeries T}
    {w : ℕ → I → TwistSeries T} (h : TwistFinite rk E x w)
    (S : I → D × (I →₀ ℕ) → ℕ → V)
    (f : ℕ → TwistSeries T) (hf : ∀ j (t : TwistSeries T), t * f j = f j * t)
    (n : ℤ) {g : G} (hg : g ∈ T.K ∧ T.good g)
    (B : ℕ) (hb : ∀ p ∈ T.anti g, ∀ j : ℕ, B < j → (f j).coeff p.2 = 0) :
    twistValue E S x (fun k t => ∑ j ∈ Finset.range (k+1), w (k-j) t * f j) n g =
      ∑ j ∈ Finset.range (B+1), ∑ p ∈ T.anti g,
        (T.sgn p.1 p.2 * (f j).coeff p.2) • twistValue E S x w (n-j) p.1 := by
  let Q := (D × (I →₀ ℕ)) × (ℕ × I)
  let L (q : Q) (j : ℕ) := (E q.1.1 * (w (q.2.1-j) q.2.2 * f j) *
    superMonomial x q.1.2).coeff g
  let A (q : Q) (j : ℕ) : V := if j ≤ q.2.1 ∧ n ≤ (q.2.1 : ℤ) then
      L q j • S q.2.2 q.1 ((q.2.1 : ℤ)-n).toNat else 0
  let e (j : ℕ) (q : Q) : Q := (q.1,q.2.1+j,q.2.2)
  have he (j : ℕ) : Function.Injective (e j) := by
    rintro ⟨d,k,t⟩ ⟨d',k',t'⟩
    simp [Q,e,Prod.mk.injEq]
  have hout (j : ℕ) (q : Q) (hq : q ∉ Set.range (e j)) : A q j = 0 := by
    apply ite_eq_right
    rintro ⟨hj,_⟩
    exact hq ⟨(q.1,q.2.1-j,q.2.2),by simp [e,Nat.sub_add_cancel hj]⟩
  have hfin (j : ℕ) : Function.HasFiniteSupport fun q => A q j := by
    obtain ⟨F,hF⟩ := (h.mul_right (f j)).exists_finset_coeff g
    apply (F.finite_toSet.image (e j)).subset
    intro q hq
    by_cases hq' : q ∈ Set.range (e j)
    · obtain ⟨q,rfl⟩ := hq'
      refine ⟨q,?_,rfl⟩
      by_contra hn
      apply hq
      simp [A,L,e,hF q hn]
    · exact (hq (hout j q hq')).elim
  have hz (q : Q) (j : ℕ) (hj : B < j) : L q j = 0 := by
    unfold L
    rw [← mul_assoc,mul_assoc _ (f j),← hf,← mul_assoc,TwistSeries.coeff_mul _ _ hg]
    exact Finset.sum_eq_zero fun p hp => by rw [hb p hp j hj,mul_zero]
  let ev : TwistSeries T →+ ℂ :=
    ⟨⟨fun t => t.coeff g,TwistSeries.coeff_zero _⟩,fun t u => TwistSeries.coeff_add t u g⟩
  calc
    _ = ∑ᶠ q : Q, ∑ j ∈ Finset.range (B+1), A q j := by
      rw [twistValue_def]
      apply finsum_congr
      intro q
      rw [Finset.mul_sum,Finset.sum_mul]
      by_cases hn : n ≤ (q.2.1 : ℤ)
      · rw [ite_eq_left hn]
        change ev _ • _ = _
        rw [map_sum,Finset.sum_smul]
        apply Finset.sum_congr_of_eq_on_inter
        · intro j _ hj
          rw [Finset.mem_range] at hj
          change L q j • _ = _
          rw [hz q j (by omega),zero_smul]
        · intro j _ hj
          rw [Finset.mem_range] at hj
          exact ite_eq_right fun h => hj (Nat.lt_succ_of_le h.1)
        · intro j hj _
          unfold A
          rw [ite_eq_left ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hj),hn⟩]
          rfl
      · rw [ite_eq_right hn]
        exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun hh => hn hh.2).symm
    _ = _ := by
      rw [finsum_sum_comm _ A (fun j _ => hfin j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TauCeti.finsum_comp_eq_of_injective (he j) _ (hout j),
        ← twistValue_mul_right h S _ (hf j) _ hg,twistValue_def]
      apply finsum_congr
      intro q
      simp only [A,e,L,Nat.add_sub_cancel,Nat.le_add_left,true_and,Nat.cast_add]
      simp only [show n ≤ (q.2.1 : ℤ) + j ↔ n-j ≤ (q.2.1 : ℤ) by omega,
          show (q.2.1 : ℤ) + j - n = q.2.1 - (n-j) by omega]
end HodgeAtoms
