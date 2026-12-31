module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

public section
namespace HodgeAtoms
open Finset
variable {R : Type} [Semiring R]

/-- Distribute independent finite sums in a product whose order must be preserved. -/
theorem bigJFixed_prod_choices {s : ℕ} {A : Fin s → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → R) :
    (List.ofFn fun i => ∑ u, x i u).prod =
      ∑ h : ∀ i, A i, (List.ofFn fun i => x i (h i)).prod := by
  classical
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => x i.succ),
      ← Equiv.sum_comp (Fin.consEquiv A), Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp [Fin.consEquiv]

/-- Choosing an ambient word independently on each sorted fibre is equivalent
to choosing the entire word, including when some fibres are empty. -/
theorem bigJFixed_fibre_choices {m s : ℕ} {I : Type} [Fintype I] (σ : Fin m → Fin s) :
    let L := fun i => univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    ∀ x : ∀ i, (Fin (L i).card → I) → R,
      (List.ofFn fun i => ∑ u, x i u).prod =
        ∑ w : Fin m → I, (List.ofFn fun i => x i (fun a => w (f i a))).prod := by
  classical
  intro L f x
  let split : (Fin m → I) → ∀ i, Fin (L i).card → I := fun w i a => w (f i a)
  have hb : Function.Bijective split := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro w v h
      funext a
      have ha : a ∈ univ.image (f (σ a)) := by
        unfold f
        rw [image_orderEmbOfFin_univ]
        simp [L]
      obtain ⟨b,_,hb⟩ := mem_image.mp ha
      exact hb ▸ congrFun (congrFun h (σ a)) b
    · have hs : ∑ i, (L i).card = m := by
        unfold L
        rw [sum_card_fiberwise_eq_card_filter]
        simp
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_fin, prod_pow_eq_pow_sum, hs]
  rw [bigJFixed_prod_choices]
  exact (Equiv.sum_comp (Equiv.ofBijective split hb)
    (fun h => (List.ofFn fun i => x i (h i)).prod)).symm

end HodgeAtoms
