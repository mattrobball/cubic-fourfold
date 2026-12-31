module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sort_fibres
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

public section
namespace HodgeAtoms
open scoped Classical
open Finset

/-- The product twisted by the total degree of preceding letters, after the inversion correction, groups by fibres. Each fibre has its internal twists and one external twist by the total weight of all earlier fibres. -/
theorem bigJFixed_twist_fibres {R : Type} [Ring R] [Algebra ℂ R]
    (T : ℤ → R →ₐ[ℂ] R) {m s : ℕ} (σ : Fin m → Fin s) (w : Fin m → ℕ) (c : Fin m → R)
    (hc : ∀ x y, c x * c y =
      (if Odd (w x : ℤ) ∧ Odd (w y : ℤ) then (-1 : ℤ) else 1) • (c y * c x))
    (ht : ∀ i r, T r (c i) = ((-1 : ℂ) ^ (r * (w i : ℤ))) • c i) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let inv := ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ σ b < σ a then w a * w b else 0
    let W := fun i => ∑ a, (w (f i a) : ℤ)
    ((-1 : ℂ) ^ inv) • (List.ofFn fun a => T (∑ b, if b < a then (w b : ℤ) else 0) (c a)).prod =
      (List.ofFn fun i : Fin s =>
        T (∑ j, if j < i then W j else 0)
          (List.ofFn fun a => T (∑ b, if b < a then (w (f i b) : ℤ) else 0) (c (f i a))).prod).prod := by
  intro L f inv W
  let ord := fun b a => σ b < σ a ∨ σ b = σ a ∧ b < a
  let d := fun a => (w a : ℤ)
  let p := fun a => ∑ b, if b < a then d b else 0
  let q := fun a => ∑ b, if ord b a then d b else 0
  have pair (r : Fin m → Fin m → Prop) [DecidableRel r] (a b)
      (h : r a b ∨ r b a ↔ a ≠ b) (hn : ¬ (r a b ∧ r b a)) :
      (if r b a then d b else 0) * d a + (if r a b then d a else 0) * d b =
        if a = b then 0 else d a * d b := by
    split_ifs <;> grind [mul_comm]
  have total (r : Fin m → Fin m → Prop) [DecidableRel r]
      (h : ∀ a b, r a b ∨ r b a ↔ a ≠ b) (hn : ∀ a b, ¬ (r a b ∧ r b a)) :
      2 * ∑ a, (∑ b, if r b a then d b else 0) * d a =
        ∑ a, ∑ b, if a = b then 0 else d a * d b := by
    simp only [sum_mul,two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => pair r a b (h a b) (hn a b)
  have pq : ∑ a, p a * d a = ∑ a, q a * d a := by
    have left := total (· < ·) (fun a b => by omega) (fun a b => by omega)
    have right := total ord (fun a b => by
      by_cases e : a = b
      · subst b; simp [ord]
      unfold ord; omega) (fun a b => by unfold ord; omega)
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) (left.trans right.symm)
  have scale {n : ℕ} (a : Fin n → ℤ) (v : Fin n → R) :
      (List.ofFn fun j => ((-1 : ℂ) ^ a j) • v j).prod =
        ((-1 : ℂ) ^ ∑ j, a j) • (List.ofFn v).prod := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ (f := v),List.prod_cons,
        ih (fun i => a i.succ) (fun i => v i.succ),smul_mul_smul_comm,
        Fin.sum_univ_succ,zpow_add₀ (by simp)]
  have changeOrder : (List.ofFn fun a => T (p a) (c a)).prod =
      (List.ofFn fun a => T (q a) (c a)).prod := by
    simp only [ht]
    rw [scale (fun a => p a * d a) c, scale (fun a => q a * d a) c,pq]
  have shifted (a b) : T (q a) (c a) * T (q b) (c b) =
      (if Odd (w a : ℤ) ∧ Odd (w b : ℤ) then (-1 : ℤ) else 1) •
        (T (q b) (c b) * T (q a) (c a)) := by
    rw [ht,ht,smul_mul_smul_comm,smul_mul_smul_comm,hc,mul_comm,smul_comm]
  have hf (i j) : σ (f i j) = i :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (L i) rfl j)).2
  have reindex (i) (g : Fin m → ℤ) : ∑ a, g (f i a) = ∑ a ∈ L i, g a := by
    rw [← Finset.sum_image (f i).injective.injOn,Finset.image_orderEmbOfFin_univ]
  have outer (i : Fin s) : (∑ j, if j < i then W j else 0) =
      ∑ a, if σ a < i then d a else 0 := by
    rw [← Finset.sum_fiberwise univ σ (fun a => if σ a < i then d a else 0)]
    refine sum_congr rfl fun j _ => ?_
    change (if j < i then ∑ a, d (f j a) else 0) = ∑ a ∈ L j, _
    rw [reindex]
    split_ifs with h
    · exact sum_congr rfl fun a ha => (ite_eq_left ((mem_filter.mp ha).2 ▸ h : σ a < i)).symm
    · exact (sum_eq_zero fun a ha => ite_eq_right (by rw [(mem_filter.mp ha).2]; exact h)).symm
  have earlier (i a) : q (f i a) = (∑ j, if j < i then W j else 0) +
      ∑ b, if b < a then d (f i b) else 0 := by
    have inner := reindex i (fun z => if z < f i a then d z else 0)
    simp only [(f i).lt_iff_lt] at inner
    rw [outer,inner]
    unfold L
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold ord
    rw [hf]
    split_ifs <;> grind
  rw [changeOrder,bigJFixed_sort_fibres σ w _ shifted]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [map_list_prod,List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
  dsimp only [Function.comp_apply]
  rw [earlier,ht,ht,map_smul,ht,smul_smul,add_mul,zpow_add₀ (by simp),mul_comm]
end HodgeAtoms
