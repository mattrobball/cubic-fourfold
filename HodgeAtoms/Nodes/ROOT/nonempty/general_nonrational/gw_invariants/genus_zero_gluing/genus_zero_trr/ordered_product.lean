module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.sign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort

public section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Split the product in permuted order at the cut, preserving both internal orders. -/
@[blueprint "HodgeAtoms.trrReorder_prod"]
theorem trrReorder_prod {M : Type*} [Monoid M] {s : ℕ} (I : Finset (Fin s))
    (v : Fin (s + 3) → M) :
    (List.ofFn fun t => v (trrReorder I t)).prod =
      (v 0 * (List.ofFn fun t => v (I.orderEmbOfFin rfl t).succ.succ.succ).prod) *
      (v 1 * (v 2 * (List.ofFn fun t => v (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ).prod)) := by
  have hi : I.card ≤ s := by simpa using Finset.card_le_univ I
  have he : s + 3 = (I.card + 1) + (Iᶜ.card + 2) := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rw [List.ofFn_congr he, List.ofFn_add, List.prod_append]
  simp only [List.ofFn_succ, List.prod_cons]
  congr 1
  · congr 1
    · exact congrArg v (trrReorder_zero I)
    · apply congrArg List.prod
      apply congrArg List.ofFn
      funext t
      apply congrArg v
      rw [trrReorder_Iblock I (by simp) (by simp)]
      apply Fin.ext
      simp [Nat.add_comm]; omega
  · congr 1
    · apply congrArg v
      rw [trrReorder_b I (by simp)]
      rfl
    · congr 1
      · apply congrArg v
        rw [trrReorder_c I (by simp)]
        rfl
      · apply congrArg List.prod
        apply congrArg List.ofFn
        funext t
        apply congrArg v
        rw [trrReorder_Jblock I (by simp; omega)]
        apply Fin.ext
        have h : I.card + 1 + (t.val + 1 + 1) - (I.card + 3) = t.val := by omega
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ, h, Fin.eta]
        omega

set_option backward.isDefEq.respectTransparency false

/-- Pullbacks of the marked classes split into the two ordered factors with the TRR sign. -/
@[blueprint "HodgeAtoms.trrReorder_externalCupProduct"]
theorem trrReorder_externalCupProduct {X Z : TopCat.{0}} {s : ℕ} (I : Finset (Fin s))
    (f : Fin (s + 3) → (Z ⟶ X)) (da db dc : ℕ) (d : Fin s → ℕ)
    (α : Fin (s + 3) → OrdinaryCohomologyRing X ℚ) :
    let H := fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let D : Fin (s + 3) → ℕ := Fin.cons da (Fin.cons db (Fin.cons dc d))
    (∀ i, ∃ a : H (D i), α i = DirectSum.of H (D i) a) →
    externalCupProduct ℚ (I.card + 1)
        (Fin.cons (f 0) (fun t => f (I.orderEmbOfFin rfl t).succ.succ.succ))
        (Fin.cons (α 0) (fun t => α (I.orderEmbOfFin rfl t).succ.succ.succ)) *
      externalCupProduct ℚ (Iᶜ.card + 2)
        (Fin.cons (f 1) (Fin.cons (f 2) (fun t => f (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)))
        (Fin.cons (α 1) (Fin.cons (α 2) (fun t => α (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))) =
    ((-1 : ℤ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (· < i), d j))) •
      externalCupProduct ℚ (s + 3) f α := by
  intro H D h
  choose a ha using h
  let σ := Equiv.ofBijective _ (trrReorder_bijective I)
  have hp := externalCupProduct_perm_koszul ℚ (s + 3) f D a σ
  have he : externalCupProduct ℚ (s + 3) (fun i => f (trrReorder I i))
      (fun i => α (trrReorder I i)) =
      bulkKoszulSign (fun i => (D i : ℤ)) (trrReorder I) •
        externalCupProduct ℚ (s + 3) f α := by
    rw [show α = fun i => DirectSum.of H (D i) (a i) from funext ha]
    exact hp
  rw [← trrReorder_sign I da db dc d, ← he]
  simp only [externalCupProduct_eq_list_prod]
  conv_lhs => simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons]
  exact (trrReorder_prod I (fun i => ordinaryCohomologyPullback ℚ (f i).hom (α i))).symm

end HodgeAtoms
