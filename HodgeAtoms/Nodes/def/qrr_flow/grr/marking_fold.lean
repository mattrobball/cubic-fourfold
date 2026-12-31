module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat
import HodgeAtoms.Nodes.«def».qrr_flow.descendant_fold_unmapped
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup

public section
namespace HodgeAtoms

universe u

/-- Apply the descendant string fold in the order specified by composition
of endomorphisms. -/
theorem qrrFlowGRRDescendantProduct {X : Type u} [AddCommGroup X] [Module ℚ X]
    {n : ℕ} (u : Fin n → Module.End ℚ X) (b : Fin n → ℕ) (l : List (Fin n)) (x : X) :
    List.foldl (fun a i => (u i).toAddMonoidHom a) x
      (l.reverse.flatMap fun i => List.replicate (b i) i) =
      (l.map fun i => u i ^ b i).prod x := by
  have rep (i : Fin n) (k : ℕ) (z : X) :
      List.foldl (fun a j => (u j).toAddMonoidHom a) z (List.replicate k i) =
        (u i ^ k) z := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, ih, pow_succ]
      rfl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_append, ih, rep, List.map_cons, List.prod_cons]
    rfl

/-- The string collision at order zero and the explicit marked terms at
positive Todd order give a single update of each descendant exponent. -/
theorem qrrFlowGRRMarkingFold {X Z : Type u} [AddCommGroup X] [AddCommGroup Z]
    [Module ℚ X] [Module ℚ Z] {n : ℕ}
    (u : Fin n → Module.End ℚ X) (v : Fin n → Module.End ℚ Z)
    (Q : X →ₗ[ℚ] Z) (S : Fin n → X →ₗ[ℚ] Z) (L : Module.End ℚ Z)
    (hu : ∀ i k, Commute (u i) (u k))
    (hv : ∀ i x, v i (Q x) = Q (u i x) + S i x)
    (hs : ∀ i x, v i (S i x) = 0)
    (hd : ∀ i k, k ≠ i → ∀ x, v k (S i x) = S i (u k x))
    (hl : ∀ i x, L (S i x) = 0)
    (j : ℕ) (b : Fin n → ℕ) (x : X) :
    let P := fun c : Fin n → ℕ => ((List.finRange n).map fun i => u i ^ c i).prod
    let P' := ((List.finRange n).map fun i => v i ^ b i).prod
    (L ^ j) (Q (P b x)) -
        (if 1 ≤ j then ∑ i, S i ((u i ^ (j-1)) (P b x)) else 0) =
      (L ^ j) (P' (Q x)) -
        ∑ i, if 1 ≤ b i + j then S i (P (Function.update b i (b i + j - 1)) x) else 0 := by
  intro P P'
  have h := descendantStringFold_unmapped (fun i => (u i).toAddMonoidHom)
    (fun i => (v i).toAddMonoidHom) Q.toAddMonoidHom (fun i => (S i).toAddMonoidHom)
    hv hs hd (List.finRange n).reverse (List.nodup_reverse.mpr (List.nodup_finRange n)) b x
  simp only [qrrFlowGRRDescendantProduct, List.toFinset_reverse, List.toFinset_finRange] at h
  change P' (Q x) = Q (P b x) + ∑ i, if b i = 0 then 0 else
    S i (P (Function.update b i (b i - 1)) x) at h
  rw [h]
  cases j with
  | zero =>
    have eq (i : Fin n) : 1 ≤ b i ↔ b i ≠ 0 := by omega
    simp only [pow_zero, one_apply_eq_self, (show ¬ 1 ≤ (0 : ℕ) by omega), ite_false, sub_zero,
      eq, Nat.add_zero, ne_eq, ite_not, add_sub_cancel_right]
  | succ k =>
    have kill : L (∑ i, if b i = 0 then 0 else S i (P (Function.update b i (b i - 1)) x)) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      split <;> simp [hl]
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, map_add, kill, add_zero,
      ite_eq_left (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ite_eq_left (by omega : 1 ≤ b i + (k + 1)), show b i + (k + 1) - 1 = b i + k by omega]
    have upd (l : List (Fin n)) (nd : l.Nodup) (mem : i ∈ l) :
        (l.map fun a => u a ^ Function.update b i (b i + k) a).prod =
        u i ^ k * (l.map fun a => u a ^ b a).prod := by
      induction l with
      | nil => simp at mem
      | cons a l ih =>
        obtain ⟨ha, nd⟩ := List.nodup_cons.mp nd
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        by_cases he : a = i
        · subst a
          have hm : (l.map fun a => u a ^ Function.update b i (b i + k) a) =
              l.map fun a => u a ^ b a := by
            apply List.map_congr_left
            intro a hmem
            rw [Function.update_of_ne (show a ≠ i from fun e => ha (e ▸ hmem))]
          rw [hm, Function.update_self, Nat.add_comm, pow_add, mul_assoc]
        · rw [Function.update_of_ne he, ih nd ((List.mem_cons.mp mem).resolve_left (Ne.symm he)),
            ← mul_assoc, ← mul_assoc, (((hu a i).pow_left (b a)).pow_right k).eq]
    dsimp only [P]
    rw [upd _ (List.nodup_finRange n) (List.mem_finRange i)]
    rfl

end HodgeAtoms
