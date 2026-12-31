module
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.RingHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_twist
public import Mathlib.Logic.Embedding.Basic
public section
namespace HodgeAtoms

/-- Extract all marked entries in the prescribed order. The residual test
is universal for realizations with the same twists and crossing signs,
even when the injection of marks does not preserve order. -/
theorem bigJFixed_slot_factor {R : Type} [Ring R] {n s : ℕ} (u : Fin n ↪ Fin s)
    (t : Fin n → R →+* R) (ε : Fin n → Fin n → ℤ) (c : Fin n → ℤ) (free : Fin s → R) :
    ∃ z : R, ∀ {H : Type} [Ring H] (F : R →+* H) (T : Fin n → H →+* H)
      (A : Fin n → H) (w : Fin s → H),
      (∀ i b, T i (F b) = F (t i b)) →
      (∀ i b, b * A i = A i * T i b) →
      (∀ i j, T i (A j) = ε i j • A j) →
      (∀ i, w (u i) = c i • A i) →
      (∀ j, j ∉ Set.range u → w j = F (free j)) →
      (List.ofFn w).prod = (List.ofFn A).prod * F z := by
  induction n generalizing free with
  | zero =>
    refine ⟨(List.ofFn free).prod,?_⟩
    intro H _ F T A w _ _ _ _ hf
    have hw : w = F ∘ free := funext fun j => hf j (by rintro ⟨i,_⟩; exact Fin.elim0 i)
    rw [hw,List.ofFn_zero,List.prod_nil,one_mul,map_list_prod,List.map_ofFn]
  | succ n ih =>
    let v : Fin n ↪ Fin s := ⟨fun i => u i.succ,fun _ _ h => Fin.succ_injective _ (u.injective h)⟩
    let a (j : Fin s) := if j = u 0 then 1 else if j < u 0 then t 0 (free j) else free j
    let b (i : Fin n) := if v i < u 0 then c i.succ * ε 0 i.succ else c i.succ
    obtain ⟨z,hz⟩ := ih v (fun i => t i.succ) (fun i j => ε i.succ j.succ) b a
    refine ⟨c 0 • z,?_⟩
    intro H _ F T A w ht hm he hw hf
    have move (x : H) : x * w (u 0) = w (u 0) * T 0 x := by
      rw [hw,mul_smul_comm,hm,smul_mul_assoc]
    let w' (j : Fin s) := if j = u 0 then 1 else if j < u 0 then T 0 (w j) else w j
    have h₁ (i : Fin n) : w' (v i) = b i • A i.succ := by
      have h : v i ≠ u 0 := fun h => Fin.succ_ne_zero i (u.injective h)
      unfold w' b
      rw [ite_eq_right h]
      split
      · change T 0 (w (u i.succ)) = _
        rw [hw,map_zsmul,he,mul_zsmul]
      · exact hw _
    have h₂ (j : Fin s) (hj : j ∉ Set.range v) : w' j = F (a j) := by
      by_cases h : j = u 0
      · simp [w',a,h]
      have hj' : j ∉ Set.range u := by
        rintro ⟨i,rfl⟩
        cases i using Fin.cases with
        | zero => exact h rfl
        | succ i => exact hj ⟨i,rfl⟩
      simp only [w',a,ite_eq_right h,hf j hj']
      split
      · exact ht _ _
      · rfl
    have eq := hz F (fun i => T i.succ) (fun i => A i.succ) w'
      (fun i => ht i.succ) (fun i => hm i.succ) (fun i j => he i.succ j.succ) h₁ h₂
    rw [bigJFixed_slot_twist (T 0) (u 0) w move,eq,hw,List.ofFn_succ (f := A),
      List.prod_cons,map_zsmul,smul_mul_assoc,mul_smul_comm,mul_assoc]
end HodgeAtoms
