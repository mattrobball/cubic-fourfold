module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

public section
namespace HodgeAtoms

/-- Separate the reversed descendant word into branch markings and the
central markings, ordering the latter by their slots and retaining the output. -/
theorem bigJFixed_marked_split {R : Type*} [Monoid R] {m s : ℕ}
    (σ : Fin m → Fin s) (free : Finset (Fin s))
    (uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin m → ℕ) (k₀ : Fin s → ℕ) (j : ℕ)
    (cap : Fin (m+1) → R) (center : Fin s → R)
    (comm : ∀ i l, Commute (cap i) (cap l))
    (hc : ∀ a : Fin m, σ a ∈ free → center (σ a) = cap a.castSucc)
    (hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a) :
    (List.ofFn fun a => cap a ^ Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod =
      (List.ofFn fun a : Fin m => if σ a ∈ free then 1 else cap a.castSucc ^ k a).prod *
        ((List.ofFn fun i => if i ∈ free then center i ^ k₀ i else 1).prod *
          cap (Fin.last m) ^ j) := by
  let word := fun a => cap a ^ Fin.snoc (α := fun _ => ℕ) k j a
  have rev : (List.ofFn word).reverse.prod = (List.ofFn word).prod := by
    symm
    apply (List.reverse_perm _).symm.prod_eq'
    rw [List.ofFn_eq_map, List.pairwise_map]
    exact List.pairwise_of_forall fun i l => ((comm i l).pow_left _).pow_right _
  let arms := fun a : Fin m => if σ a ∈ free then (1 : R) else cap a.castSucc ^ k a
  let rest := fun a : Fin m => if σ a ∈ free then cap a.castSucc ^ k a else 1
  have mul : (List.ofFn fun a : Fin m => cap a.castSucc ^ k a).prod =
      (List.ofFn arms).prod * (List.ofFn rest).prod := by
    have eq : (fun a : Fin m => cap a.castSucc ^ k a) = fun i => arms i * rest i := by
      funext i
      by_cases h : σ i ∈ free <;> simp [arms,rest,h]
    rw [eq,List.ofFn_eq_map,List.ofFn_eq_map,List.ofFn_eq_map]
    apply List.prod_map_mul_of_pairwise_commute
    apply List.pairwise_of_forall
    intro a b
    dsimp [arms,rest]
    split_ifs
    · exact Commute.one_right _
    · exact ((comm _ _).pow_left _).pow_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  let slots := fun i => center i ^ k₀ i
  let labels := (List.finRange m).filter (fun a => decide (σ a ∈ free))
  let indices := (List.finRange s).filter (fun i => decide (i ∈ free))
  have perm : (labels.map σ).Perm indices := by
    have hn : labels.Nodup := (List.nodup_finRange m).filter _
    have hm := hn.map_on (f := σ) (by
      intro x hx y _ e
      exact (uniq (σ x) (of_decide_eq_true (List.mem_filter.mp hx).2)).unique rfl e.symm)
    apply (List.perm_ext_iff_of_nodup hm ((List.nodup_finRange s).filter _)).mpr
    intro i
    simp only [labels,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    exact ⟨by rintro ⟨x,h,rfl⟩; exact h, fun h => ⟨_,(uniq i h).choose_spec.1.symm ▸ h,(uniq i h).choose_spec.1⟩⟩
  have filtered {ι : Type} (l : List ι) (f : ι → Fin s) :
      (l.map fun a => if f a ∈ free then slots (f a) else 1).prod =
        ((l.filter fun a => decide (f a ∈ free)).map (slots ∘ f)).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : f a ∈ free <;> simp [h,ih]
  have reindex : (List.ofFn rest).prod =
      (List.ofFn fun i => if i ∈ free then slots i else 1).prod := by
    have e : rest = fun a => if σ a ∈ free then slots (σ a) else 1 := by
      funext a
      by_cases h : σ a ∈ free
      · simp [rest,slots,h,hc a h,hk a h]
      · simp [rest,h]
    rw [e,List.ofFn_eq_map,List.ofFn_eq_map,filtered _ σ]
    refine Eq.trans ?_ (filtered (List.finRange s) id).symm
    rw [← List.map_map]
    apply (perm.map slots).prod_eq'
    rw [List.pairwise_map,List.pairwise_map]
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have h₁ := of_decide_eq_true (List.mem_filter.mp ha).2
    have h₂ := of_decide_eq_true (List.mem_filter.mp hb).2
    dsimp [slots]
    rw [hc a h₁,hc b h₂]
    exact ((comm _ _).pow_left _).pow_right _
  rw [rev, List.ofFn_succ']
  simp only [word,Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,List.prod_append,
    List.prod_singleton,mul,reindex,mul_assoc]
  rfl

/-- Pull central descendant powers through a pushforward. Only the free
slot and output caps need an intertwining relation. -/
theorem bigJFixed_cap_projection {K M N : Type*} [CommRing K]
    [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N] {s : ℕ}
    (free : Finset (Fin s)) (k₀ : Fin s → ℕ) (j : ℕ)
    (push : M → N) (ψ : Fin (s+1) → Module.End K M)
    (center : Fin s → Module.End K N) (out : Module.End K N)
    (hc : ∀ i ∈ free, ∀ x, center i (push x) = push (ψ i.castSucc x))
    (ho : ∀ x, out (push x) = push (ψ (Fin.last s) x)) :
    ∀ x, ((List.ofFn fun i => if i ∈ free then center i ^ k₀ i else 1).prod *
        out ^ j) (push x) =
      push (((List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod *
        ψ (Fin.last s) ^ j) x) := by
  have power (f : Module.End K M) (g : Module.End K N)
      (h : ∀ x, g (push x) = push (f x)) (n : ℕ) (x : M) :
      (g ^ n) (push x) = push ((f ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h]
  have prod (l : List (Fin s)) (x : M) :
      (l.map fun i => if i ∈ free then center i ^ k₀ i else 1).prod (push x) =
        push ((l.map fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod x) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
        mul_apply_eq_comp,mul_apply_eq_comp,ih]
      by_cases hi : i ∈ free
      · rw [ite_eq_left hi,ite_eq_left hi,power _ _ (hc i hi)]
      · rw [ite_eq_right hi,ite_eq_right hi]
        rfl
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,power _ _ ho,List.ofFn_eq_map,List.ofFn_eq_map,prod]

end HodgeAtoms
