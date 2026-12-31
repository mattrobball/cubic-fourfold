module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.BooleanAlgebra

public section

namespace HodgeAtoms

/-- Group commuting operations at the surviving marks by component. -/
@[blueprint "HodgeAtoms.trrLabel_fold"]
theorem trrLabel_fold {s : ℕ} (I : Finset (Fin s))
    {V : Type*} (step : V → Fin (s + 3) → V)
    (comm : ∀ x i j, step (step x i) j = step (step x j) i)
    (b : Fin (s + 3) → ℕ) (x : V) :
    let L : Fin (I.card + 1) → Fin (s + 3) :=
      Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
    let R : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
      Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
    ((List.finRange (s + 3)).flatMap (fun i => List.replicate (b i) i)).foldl step x =
      ((List.finRange (Iᶜ.card + 2)).flatMap (fun i => List.replicate (b (R i)) i)).foldl
        (fun z i => step z (R i))
        (((List.finRange (I.card + 1)).flatMap (fun i => List.replicate (b (L i)) i)).foldl
          (fun z i => step z (L i)) x) := by
  intro L R
  have h : (List.finRange (s + 3)).Perm
      (((List.finRange _).map L) ++ ((List.finRange _).map R)) := by
    apply List.Subperm.perm_of_length_le
    · apply List.subperm_of_subset (List.nodup_finRange _)
      intro i _
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
      refine Fin.cases (.inl ⟨0, rfl⟩) (fun j => ?_) i
      refine Fin.cases (.inr ⟨0, rfl⟩) (fun k => ?_) j
      refine Fin.cases (.inr ⟨(0 : Fin (Iᶜ.card + 1)).succ, rfl⟩) (fun t => ?_) k
      by_cases ht : t ∈ I
      · obtain ⟨a, ha⟩ : t ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact ht
        exact .inl ⟨a.succ, by simp [L, ha]⟩
      · obtain ⟨a, ha⟩ : t ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr ht
        exact .inr ⟨a.succ.succ, by simp [R, ha]⟩
    · have hc := Finset.card_add_card_compl I
      simp only [Fintype.card_fin] at hc
      simp only [List.length_append, List.length_map, List.length_finRange]
      omega
  have hp := h.flatMap_right (fun i => List.replicate (b i) i)
  refine (hp.foldl_eq' (f := step) (fun i _ j _ z => comm z i j) x).trans ?_
  simp only [List.flatMap_append, List.flatMap_map, List.foldl_append]
  have aux {n : ℕ} (e : Fin n → Fin (s + 3)) (a : List (Fin n)) (z : V) :
      (a.flatMap (fun i => List.replicate (b (e i)) (e i))).foldl step z =
      (a.flatMap (fun i => List.replicate (b (e i)) i)).foldl (fun y i => step y (e i)) z := by
    simpa only [List.map_flatMap, List.map_replicate, Function.comp_def] using
      (List.foldl_map (f := e) (g := step) (l := a.flatMap (fun i => List.replicate (b (e i)) i))
        (init := z))
  rw [aux L, aux R]

end HodgeAtoms
