module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Defs

public section

namespace HodgeAtoms

/-- The fold of a pairwise commuting family of operators over a list depends only on
the list up to permutation, for every initial value. -/
theorem foldl_apply_perm_of_commuting {α ι : Type*} (c : ι → α → α)
    (hcomm : ∀ i j (x : α), c i (c j x) = c j (c i x))
    {l₁ l₂ : List ι} (h : List.Perm l₁ l₂) (init : α) :
    l₁.foldl (fun acc i => c i acc) init = l₂.foldl (fun acc i => c i acc) init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (c x init)
  | swap x y l =>
    simp only [List.foldl_cons]
    rw [hcomm x y init]
  | trans _ _ ih₁ ih₂ => exact (ih₁ init).trans (ih₂ init)

/-- Folding operators over a mapped list is folding the renamed operators over the
original list. -/
theorem foldl_apply_map {α ι κ : Type*} (c : κ → α → α) (f : ι → κ) (l : List ι)
    (init : α) :
    (l.map f).foldl (fun acc i => c i acc) init =
      l.foldl (fun acc i => c (f i) acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (c (f x) init)

/-- The list of markings with multiplicities `b ∘ σ` is a permutation of the list of
markings with multiplicities `b`, renamed by `σ.symm`. -/
theorem markings_perm_map_symm {n : ℕ} (b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    List.Perm ((List.finRange n).flatMap (fun i => List.replicate ((b ∘ σ) i) i))
      (((List.finRange n).flatMap (fun i => List.replicate (b i) i)).map σ.symm) := by
  have hRHS : (((List.finRange n).flatMap (fun i => List.replicate (b i) i)).map σ.symm)
      = (List.finRange n).flatMap (fun j => List.replicate (b j) (σ.symm j)) := by
    simp only [List.map_flatMap, List.map_replicate]
  have hperm : List.Perm ((List.finRange n).map σ) (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup
      ((List.nodup_map_iff σ.injective).2 (List.nodup_finRange n))
      (List.nodup_finRange n)]
    intro a
    constructor
    · intro _
      exact List.mem_finRange a
    · intro _
      exact List.mem_map.2 ⟨σ.symm a, List.mem_finRange _, Equiv.apply_symm_apply σ a⟩
  have hflat := hperm.flatMap (f := fun j : Fin n => List.replicate (b j) (σ.symm j))
    (g := fun j : Fin n => List.replicate (b j) (σ.symm j)) (fun _ _ => List.Perm.refl _)
  rw [List.flatMap_map] at hflat
  rw [hRHS]
  refine (List.Perm.flatMap_left (List.finRange n) ?_).trans hflat
  intro i _
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact List.Perm.refl _

end HodgeAtoms
