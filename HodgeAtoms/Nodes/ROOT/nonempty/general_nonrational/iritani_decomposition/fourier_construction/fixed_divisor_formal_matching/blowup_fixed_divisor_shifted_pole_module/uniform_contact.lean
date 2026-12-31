module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Insert

public section

namespace HodgeAtoms

/-- A relation tested against every last insertion is preserved by right
multiplication by any polynomial, without commutativity of the coefficient ring. -/
theorem descendant_recurrence_mul {A H : Type*} [CommRing A] [Ring H] [Module A H]
    (v : ℕ → Module.Dual A H) (E : H) (P Q : Polynomial H)
    (h : ∀ (q : ℕ) (b : H), P.sum (fun j c => v (q + j) (E * c * b)) = 0)
    (q : ℕ) (b : H) :
    (P * Q).sum (fun j c => v (q + j) (E * c * b)) = 0 := by
  have ha (p r : Polynomial H) (n : ℕ) (x : H) :
      (p + r).sum (fun j c => v (n + j) (E * c * x)) =
      p.sum (fun j c => v (n + j) (E * c * x)) +
      r.sum (fun j c => v (n + j) (E * c * x)) :=
    by apply Polynomial.sum_add_index <;> simp [mul_add, add_mul]
  induction Q using Polynomial.induction_on' with
  | add p r hp hr => rw [mul_add, ha, hp, hr, add_zero]
  | monomial n a =>
    refine Eq.trans ?_ (h (q + n) (a * b))
    clear h
    induction P using Polynomial.induction_on' with
    | add p r hp hr => rw [add_mul, ha, ha, hp, hr]
    | monomial m c =>
      rw [Polynomial.monomial_mul_monomial, Polynomial.sum_monomial_index _ _ (by simp),
        Polynomial.sum_monomial_index _ _ (by simp), Nat.add_comm m n, Nat.add_assoc]
      simp only [mul_assoc]

/-- A finite family of contact relations admits common bounds for the largest
positive shift and the power of the loop variable. -/
theorem uniform_contact_recurrence {A H Δ : Type*} [CommRing A] [Ring H] [Module A H]
    (cor : Δ → ℕ → List H → Module.Dual A H) (E : H)
    (h : ∀ (d : Δ) (n : ℕ), ∃ m e : ℕ, ∀ xs : List H, xs.length = n → ∀ q b,
      (((List.range m).map (fun k => Polynomial.C E + (k + 1) • Polynomial.X)).prod *
        Polynomial.X ^ e).sum (fun j c => cor d (q + j) xs (E * c * b)) = 0)
    (s : Finset (Δ × ℕ)) :
    ∃ (l : List ℕ+) (e : ℕ), l.Nodup ∧ ∀ d (xs : List H), (d, xs.length) ∈ s → ∀ q b,
      ((l.map (fun k => Polynomial.C E + k.val • Polynomial.X)).prod * Polynomial.X ^ e).sum
        (fun j c => cor d (q + j) xs (E * c * b)) = 0 := by
  classical
  let f : ℕ → Polynomial H := fun k => Polynomial.C E + (k + 1) • Polynomial.X
  let R (m e : ℕ) (d : Δ) (xs : List H) := ∀ (q : ℕ) (b : H),
    (((List.range m).map f).prod * Polynomial.X ^ e).sum
      (fun j c => cor d (q + j) xs (E * c * b)) = 0
  have mono {m e M N : ℕ} {d : Δ} {xs : List H} (hm : m ≤ M) (he : e ≤ N)
      (hr : R m e d xs) : R M N d xs := by
    have hM : R M e d xs := by
      refine Nat.le_induction (motive := fun i _ => R i e d xs) hr ?_ M hm
      intro i _ ih
      unfold R
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ((Polynomial.commute_X (f i)).pow_left e).symm.right_comm]
      exact descendant_recurrence_mul (fun q => cor d q xs) E _ _ ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    unfold R
    rw [pow_add, ← mul_assoc]
    exact descendant_recurrence_mul (fun q => cor d q xs) E _ _ hM
  have hs : ∃ m e, ∀ d (xs : List H), (d, xs.length) ∈ s → R m e d xs := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨m, e, ih⟩ := ih
      obtain ⟨n, k, hn⟩ := h a.1 a.2
      refine ⟨m + n, e + k, fun d xs hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with hax | hx
      · subst a
        exact mono (m := n) (e := k) (by omega) (by omega) (hn xs rfl)
      · exact mono (by omega) (by omega) (ih d xs hx)
  obtain ⟨m, e, hm⟩ := hs
  let pos : ℕ → ℕ+ := fun k => ⟨k + 1, Nat.succ_pos k⟩
  have hinj : Function.Injective pos := fun _ _ hxy => Nat.succ.inj (congrArg PNat.val hxy)
  refine ⟨(List.range m).map pos, e, List.nodup_range.map hinj, ?_⟩
  rw [List.map_map]
  exact hm

end HodgeAtoms
