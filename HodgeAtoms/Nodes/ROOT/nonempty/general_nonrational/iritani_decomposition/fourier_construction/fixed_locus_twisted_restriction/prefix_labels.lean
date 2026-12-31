module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Data.Fintype.EquivFin
public section
namespace HodgeAtoms

/-- All labels of the shorter star, including the final attaching mark, with
the bijection recovering the original numbering after the final gluing. -/
theorem bigJFixed_prefix_labels {n k : ℕ} {m : Fin (n+2) → ℕ}
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (ha : Function.Injective fun j => (⟨c j, a j⟩ : Σ i, Fin (m i)))
    (hu : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨0, u w⟩)
    (hv : ∀ j w, (⟨c j, a j⟩ : Σ i, Fin (m i)) ≠ ⟨w.succ, v w⟩)
    (full : ∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin (n+1), (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) :
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∃ (h : ℕ) (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      Function.Injective (fun j => (⟨C j,A j⟩ : Σ i, Fin (M i))) ∧
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨0,U w⟩) ∧
      (∀ j w, (⟨C j,A j⟩ : Σ i, Fin (M i)) ≠ ⟨w.succ,V w⟩) ∧
      (∀ i (y : Fin (M i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨C j,A j⟩) ∨
        (∃ w, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨0,U w⟩) ∨
        ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (M i)) = ⟨w.succ,V w⟩) ∧
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ ∧
      (∀ t : {t // t ≠ l}, let w := e (.inl t)
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) ∧
      (∀ t : {t // t ≠ v (Fin.last n)}, let w := e (.inr t)
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c w,a w⟩) := by
  classical
  intro M U V
  let L := Σ i, Fin (M i)
  let Free := fun t : L => (∀ w : Fin n, t ≠ ⟨0,U w⟩) ∧ (∀ w : Fin n, t ≠ ⟨w.succ,V w⟩)
  let e := (Fintype.equivFin {t : L // Free t}).symm
  let D := fun j => (e j).val
  have inj : Function.Injective D := fun _ _ h => e.injective (Subtype.ext h)
  have complete (i) (y : Fin (M i)) : (∃ j, (⟨i,y⟩ : L) = D j) ∨
      (∃ w : Fin n, (⟨i,y⟩ : L) = ⟨0,U w⟩) ∨ ∃ w : Fin n, (⟨i,y⟩ : L) = ⟨w.succ,V w⟩ := by
    by_cases h : Free ⟨i,y⟩
    · exact .inl ⟨e.symm ⟨_,h⟩, by simp [D]⟩
    · right
      by_contra! hf
      exact h hf
  have free : Free ⟨0,u (Fin.last n)⟩ := by
    constructor
    · intro w h
      exact Fin.castSucc_ne_last w (u.injective (eq_of_heq (Sigma.mk.inj h).2).symm)
    · intro w h
      exact w.succ_ne_zero (congrArg Sigma.fst h.symm)
  let l := e.symm ⟨_, free⟩
  have hj : D l = ⟨0,u (Fin.last n)⟩ := by simp [D,l]
  let T := Σ i, Fin (m i)
  let J : L → T := Sigma.map Fin.castSucc (fun _ => id)
  have ji : Function.Injective J :=
    (Fin.castSucc_injective _).sigma_map (fun _ => Function.injective_id)
  let F : OneNodeMarks l (v (Fin.last n)) → T :=
    Sum.elim (fun t => J (D t.val)) (fun t => ⟨Fin.last (n+1),t.val⟩)
  have fi : Function.Injective F := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (inj (ji h)))
    · exact (Fin.castSucc_ne_last (D x.val).1 (congrArg Sigma.fst h)).elim
    · exact (Fin.castSucc_ne_last (D y.val).1 (congrArg Sigma.fst h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
  have hit (x) : ∃ j, F x = ⟨c j,a j⟩ := by
    rcases full (F x).1 (F x).2 with h|⟨w,h⟩|⟨w,h⟩
    · exact h
    · cases x with
      | inl t =>
        exfalso
        change J (D t.val) = ⟨0,u w⟩ at h
        revert h
        refine Fin.lastCases (fun h => t.property (inj ((ji h).trans hj.symm)))
          (fun i h => (e t.val).property.1 i (ji h)) w
      | inr t => exact (Fin.succ_ne_zero (Fin.last n) (congrArg Sigma.fst h)).elim
    · exfalso
      change F x = ⟨w.succ,v w⟩ at h
      revert h
      refine Fin.lastCases ?_ (fun i => ?_) w
      · rintro h
        cases x with
        | inl t => exact Fin.castSucc_ne_last (D t.val).1 (congrArg Sigma.fst h)
        | inr t => exact t.property (eq_of_heq (Sigma.mk.inj h).2)
      · intro h
        cases x with
        | inl t => exact (e t.val).property.2 i (ji h)
        | inr t => exact Fin.castSucc_ne_last i.succ (congrArg Sigma.fst h.symm)
  choose f hf using hit
  have cover (i) (y : Fin (m i)) (j) (h : (⟨i,y⟩ : T) = ⟨c j,a j⟩) : ∃ x, f x = j := by
    suffices ∃ x, F x = ⟨i,y⟩ by
      obtain ⟨x,hx⟩ := this
      exact ⟨x,ha ((hf x).symm.trans (hx.trans h))⟩
    revert y
    refine Fin.lastCases ?_ (fun r => ?_) i
    · intro y h
      exact ⟨.inr ⟨y,fun hy => hv j (Fin.last n) (h.symm.trans (by rw [hy]; rfl))⟩, rfl⟩
    · intro y h
      rcases complete r y with ⟨d,hd⟩|⟨w,hw⟩|⟨w,hw⟩
      · have ne : d ≠ l := by
          rintro rfl
          exact hu j (Fin.last n) (h.symm.trans (congrArg J (hd.trans hj)))
        exact ⟨.inl ⟨d,ne⟩, congrArg J hd.symm⟩
      · exact (hu j w.castSucc (h.symm.trans (congrArg J hw))).elim
      · exact (hv j w.castSucc (h.symm.trans (congrArg J hw))).elim
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => fi ?_,fun j => cover (c j) (a j) j rfl⟩
    rw [hf,hf,h]
  exact ⟨_,fun j => (D j).1,fun j => (D j).2,l,Equiv.ofBijective f bij,inj,
    fun i => (e i).property.1,fun i => (e i).property.2,complete,congrArg J hj,
    fun t => hf (.inl t),fun t => hf (.inr t)⟩

end HodgeAtoms
