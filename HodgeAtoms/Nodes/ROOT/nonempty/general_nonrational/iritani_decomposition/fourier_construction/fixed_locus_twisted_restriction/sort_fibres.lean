module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace HodgeAtoms
open scoped Classical

/-- Sorting a homogeneous word by slot while retaining the input order within every slot costs precisely the weighted inversion sign. -/
theorem bigJFixed_sort_fibres {R : Type} [Ring R] [Algebra ℂ R] {m s : ℕ}
    (σ : Fin m → Fin s) (w : Fin m → ℕ) (c : Fin m → R)
    (hc : ∀ x y, c x * c y =
      (if Odd (w x : ℤ) ∧ Odd (w y : ℤ) then (-1 : ℤ) else 1) • (c y * c x)) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let inv := ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ σ b < σ a then w a * w b else 0
    ((-1 : ℂ) ^ inv) • (List.ofFn c).prod =
      (List.ofFn fun i : Fin s =>
        (List.ofFn fun j : Fin (L i).card => c ((L i).orderEmbOfFin rfl j)).prod).prod := by
  intro L inv
  let key := fun a => toLex (σ a,a)
  let f := fun i => (L i).orderEmbOfFin rfl
  let block := fun i => List.ofFn fun j : Fin (L i).card => key (f i j)
  let sorted := (List.ofFn block).flatten
  have hkey (i j) : σ (f i j) = i :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (L i) rfl j)).2
  have ordered : sorted.Pairwise (· < ·) := by
    apply List.pairwise_flatten.mpr
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      refine List.pairwise_ofFn.mpr fun a b h => Prod.Lex.lt_iff.mpr (.inr ⟨?_,(f i).strictMono h⟩)
      exact (hkey i a).trans (hkey i b).symm
    · refine List.pairwise_ofFn.mpr fun i j hij x hx y hy => ?_
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hy
      exact Prod.Lex.lt_iff.mpr (.inl (show σ (f i a) < σ (f j b) by rw [hkey,hkey]; exact hij))
  have perm : (List.ofFn key).Perm sorted := by
    have inj : Function.Injective key := fun a b h => congrArg (fun z => (ofLex z).2) h
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr inj) ordered.nodup).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
      have ha : a ∈ Set.range (f (σ a)) := by
        rw [show Set.range (f (σ a)) = ↑(L (σ a)) from Finset.range_orderEmbOfFin _ _]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      obtain ⟨j,hj⟩ := ha
      exact List.mem_flatten.mpr ⟨block (σ a),List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_ofFn.mpr ⟨j,congrArg key hj⟩⟩
    · intro hx
      obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
      exact List.mem_ofFn.mpr ⟨f i a,rfl⟩
  have eq : (List.ofFn key).insertionSort (· ≤ ·) = sorted :=
    List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _)
      (ordered.imp (fun h => le_of_lt h)) ((List.perm_insertionSort _ _).trans perm)
  let d := fun z : Fin s ×ₗ Fin m => (w (ofLex z).2 : ℤ)
  let g := fun z : Fin s ×ₗ Fin m => c (ofLex z).2
  have e := list_prod_ofFn_koszul d g (fun x y => hc _ _) key
  have he : bulkKoszulSign d key = (-1 : ℤ)^inv := by
    unfold bulkKoszulSign inv
    simp only [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    change (-1 : ℤ) ^ (if a < b ∧ Odd (w a : ℤ) ∧ Odd (w b : ℤ) ∧ key b < key a then
      (1 : ℕ) else 0) = _
    by_cases h : a < b
    · have lt : key b < key a ↔ σ b < σ a := by
        rw [Prod.Lex.lt_iff]
        exact or_iff_left (fun q => (not_lt.mpr h.le) q.2)
      simp only [h,true_and,lt,Int.odd_natCast]
      by_cases v : σ b < σ a
      · simp only [v,and_true,ite_true,← Nat.odd_mul]
        split_ifs with ho
        · rw [ho.neg_one_pow,pow_one]
        · rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow,pow_zero]
      · simp [v]
    · simp [h]
  rw [eq,he] at e
  change ((-1 : ℂ) ^ inv) • (List.ofFn fun i => g (key i)).prod = _
  rw [e]
  have cast : ((-1 : ℤ)^inv) • (sorted.map g).prod =
      ((-1 : ℂ)^inv) • (sorted.map g).prod := by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    simp
  rw [cast,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  simp only [sorted,block,List.map_flatten,List.prod_flatten,List.map_ofFn,Function.comp_def]
  rfl
end HodgeAtoms
