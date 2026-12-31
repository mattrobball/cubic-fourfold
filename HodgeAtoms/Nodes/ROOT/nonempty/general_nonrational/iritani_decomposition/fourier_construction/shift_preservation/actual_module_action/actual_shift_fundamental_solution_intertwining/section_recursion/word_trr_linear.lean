module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Module
public noncomputable section
namespace HodgeAtoms
open scoped Classical

variable {R H I J : Type} [CommRing R] [AddCommGroup H] [Module R H]

theorem wordTRRExtend [DecidableEq I] [Fintype I] [Fintype J]
    (b : Module.Basis J R H) (P : I → J → Prop) (F : (I → H) → H)
    (hlin : ∀ x i, IsLinearMap R (fun z => F (Function.update x i z)))
    (hb : ∀ a : I → J, (∀ i, P i (a i)) → F (fun i => b (a i)) = 0)
    (x : I → H) (hx : ∀ i j, b.repr (x i) j ≠ 0 → P i j) : F x = 0 := by
  suffices ∀ s : Finset I, ∀ v : I → H, (∀ i ∈ s, v i = x i) →
      (∀ i ∉ s, ∃ j, P i j ∧ v i = b j) → F v = 0 from
    this Finset.univ x (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    choose a ha he using fun i => hv i (Finset.notMem_empty _)
    rw [funext he]
    exact hb a ha
  | @insert i s hi ih =>
    intro v hv hv'
    let L : H →ₗ[R] H := (hlin v i).mk' _
    have hL : L (x i) = F v := by
      rw [← hv i (Finset.mem_insert_self _ _)]
      change F (Function.update v i (v i)) = _
      rw [Function.update_eq_self]
    rw [← hL, ← b.sum_repr (x i), map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    by_cases h : b.repr (x i) j = 0
    · rw [h, zero_smul]
    have hz : L (b j) = 0 := by
      apply ih (Function.update v i (b j))
      · intro k hk
        rw [Function.update_of_ne (show k ≠ i from fun he => hi (he ▸ hk))]
        exact hv k (Finset.mem_insert_of_mem hk)
      intro k hk
      by_cases he : k = i
      · subst k
        exact ⟨j, hx i j h, Function.update_self ..⟩
      rw [Function.update_of_ne he]
      exact hv' k (by simp [he, hk])
    rw [hz, smul_zero]

theorem wordTRRSlot [DecidableEq I] (C : List H → H)
    (h : ∀ l r : List H, IsLinearMap R fun z => C (l ++ z :: r))
    (l : List I) (hl : l.Nodup) (x : I → H) (i : I) (hi : i ∈ l) :
    IsLinearMap R fun z => C (l.map (Function.update x i z)) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  have hnd := List.nodup_append.mp hl
  have h₁ : i ∉ a := fun hi => hnd.2.2 i hi i List.mem_cons_self rfl
  have h₂ := (List.nodup_cons.mp hnd.2.1).1
  simp only [List.map_append, List.map_cons, Function.update_self,
    hnd.1.map_update, (List.nodup_cons.mp hnd.2.1).2.map_update, h₁, h₂, ite_false]
  exact h _ _

theorem wordTRRSubword [DecidableEq I] (C D : List H → H)
    (hc : ∀ l r : List H, IsLinearMap R fun z => C (l ++ z :: r))
    (hd : ∀ l r : List H, IsLinearMap R fun z => D (l ++ z :: r))
    (l r : List I) (hl : l.Nodup) (hr : r.Nodup) (x : I → H) (i : I)
    (hi : i ∈ l ↔ i ∉ r) :
    IsLinearMap R fun z => D (C (l.map (Function.update x i z)) :: r.map (Function.update x i z)) := by
  by_cases h : i ∈ l
  · have hL := wordTRRSlot C hc l hl x i h
    have hR : IsLinearMap R (fun z => D (z :: r.map x)) := hd [] _
    have hconst : ∀ z, r.map (Function.update x i z) = r.map x :=
      fun z => (hr.map_update x i z).trans (ite_eq_right (hi.mp h))
    simp only [hconst]
    exact ⟨fun u v => by rw [hL.map_add, hR.map_add], fun c u => by rw [hL.map_smul, hR.map_smul]⟩
  · have hconst : ∀ z, l.map (Function.update x i z) = l.map x :=
      fun z => (hl.map_update x i z).trans (ite_eq_right h)
    simp only [hconst]
    exact wordTRRSlot (fun l' => D (C (l.map x) :: l'))
      (fun a b => hd (C (l.map x) :: a) b) r hr x i (not_not.mp (mt hi.mpr h))

theorem wordTRRLinear {n : ℕ} {D : Type}
    (C : D → ℕ → List H → H)
    (hC : ∀ d k (l r : List H), IsLinearMap R fun z => C d k (l ++ z :: r))
    (d : D) (k : ℕ) (s : Finset (D × D)) (sg : Finset (Fin n) → R)
    (x : Option (Option (Fin n)) → H) (i : Option (Option (Fin n))) :
    IsLinearMap R fun z =>
      let y := Function.update x i z
      C d (k+1) (y none :: y (some none) :: (List.finRange n).map (fun j => y (some (some j)))) -
        ∑ p ∈ s, ∑ U : Finset (Fin n), sg U •
          C p.2 k (C p.1 0 (y none :: y (some none) ::
            (U.sort (· ≤ ·)).map (fun j => y (some (some j)))) ::
            (Uᶜ.sort (· ≤ ·)).map (fun j => y (some (some j)))) := by
  let f : Fin n → Option (Option (Fin n)) := fun j => some (some j)
  have hf : Function.Injective f := fun _ _ he => Option.some.inj (Option.some.inj he)
  let l (a : List (Fin n)) := none :: some none :: a.map f
  have hn : ∀ a : List (Fin n), a.Nodup → (l a).Nodup := by
    intro a ha
    have := ha.map hf
    exact List.nodup_cons.mpr ⟨by simp [f], List.nodup_cons.mpr ⟨by simp [f], this⟩⟩
  have h₁ := wordTRRSlot (C d (k+1)) (hC _ _) _ (hn _ (List.nodup_finRange n)) x i
    (by rcases i with _ | (_ | j) <;> simp [l, f])
  have h₂ (p : D × D) (U : Finset (Fin n)) :=
    wordTRRSubword (C p.1 0) (C p.2 k) (hC _ _) (hC _ _) _ _
      (hn _ (Finset.sort_nodup U (· ≤ ·))) ((Finset.sort_nodup Uᶜ (· ≤ ·)).map hf) x i
      (by rcases i with _ | (_ | j) <;> simp [l, f, Finset.mem_sort])
  simp only [l, f, List.map_cons, List.map_map, Function.comp_def] at h₁ h₂
  constructor
  · intro a b
    dsimp only
    rw [h₁.map_add, sub_add_sub_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U _ => by rw [(h₂ p U).map_add, smul_add]
  · intro c a
    dsimp only
    rw [h₁.map_smul, smul_sub]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ => by rw [(h₂ p U).map_smul, smul_comm]

end HodgeAtoms
