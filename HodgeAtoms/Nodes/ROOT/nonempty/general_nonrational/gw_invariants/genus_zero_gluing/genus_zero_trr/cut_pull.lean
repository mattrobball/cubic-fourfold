module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.ordered_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import Mathlib.Data.Finset.Sort

public section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Pull the signed insertion class back to a space with compatible coordinates on
the two branches. There is no condition on the forgotten node. -/
@[blueprint "HodgeAtoms.trrCutProduct_pull"]
theorem trrCutProduct_pull {X L R Z : TopCat.{0}} {s : ℕ} (I : Finset (Fin s))
    (f : Fin (s + 3) → (Z ⟶ X)) (g : Fin (I.card + 2) → (L ⟶ X))
    (h : Fin (Iᶜ.card + 3) → (R ⟶ X)) (da db dc : ℕ) (d : Fin s → ℕ) :
    let H := fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    ∀ (a : H da) (b : H db) (c : H dc) (γ : ∀ i, H (d i)),
    let v := fun i => DirectSum.of H (d i) (γ i)
    let u : Fin (s + 3) → ⨁ r, H r :=
      Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b) (Fin.cons (DirectSum.of H dc c) v))
    let A := externalCupProduct ℚ (I.card + 1) (fun t => g t.castSucc)
      (Fin.cons (DirectSum.of H da a) (fun t => v (I.orderEmbOfFin rfl t)))
    let B := externalCupProduct ℚ (Iᶜ.card + 2) (fun t => h t.succ)
      (Fin.cons (DirectSum.of H db b) (Fin.cons (DirectSum.of H dc c)
        (fun t => v (Iᶜ.orderEmbOfFin rfl t))))
    let sign : ℤ := (-1 : ℤ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (· < i), d j))
    ∀ (W : TopCat.{0}) (l : W ⟶ L) (r : W ⟶ R) (q : W ⟶ Z),
      q ≫ f 0 = l ≫ g 0 → q ≫ f 1 = r ≫ h 1 → q ≫ f 2 = r ≫ h 2 →
      (∀ t, q ≫ f (I.orderEmbOfFin rfl t).succ.succ.succ = l ≫ g t.succ.castSucc) →
      (∀ t, q ≫ f (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ = r ≫ h t.succ.succ.succ) →
      ordinaryCohomologyPullback ℚ q.hom (sign • externalCupProduct ℚ _ f u) =
        ordinaryCohomologyPullback ℚ l.hom A * ordinaryCohomologyPullback ℚ r.hom B := by
  intro H a b c γ v u A B sign W l r q ha hb hc hI hJ
  let D : Fin (s + 3) → ℕ := Fin.cons da (Fin.cons db (Fin.cons dc d))
  have hu : ∀ i, ∃ x : H (D i), u i = DirectSum.of H (D i) x := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨a, rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨b, rfl⟩
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨c, rfl⟩
        | succ i => simp only [D, u, Fin.cons_succ]; exact ⟨γ i, rfl⟩
  let F := fun t => q ≫ f t
  have hl : (Fin.cons (F 0) (fun t => F (I.orderEmbOfFin rfl t).succ.succ.succ) :
      Fin (I.card + 1) → (W ⟶ X)) = fun t => l ≫ g t.castSucc := by
    funext t
    cases t using Fin.cases with
    | zero => exact ha
    | succ t => rw [Fin.cons_succ]; exact hI t
  have hr : (Fin.cons (F 1) (Fin.cons (F 2)
      (fun t => F (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
      Fin (Iᶜ.card + 2) → (W ⟶ X)) = fun t => r ≫ h t.succ := by
    funext t
    cases t using Fin.cases with
    | zero => exact hb
    | succ t =>
      rw [Fin.cons_succ]
      cases t using Fin.cases with
      | zero => exact hc
      | succ t => rw [Fin.cons_succ]; exact hJ t
  have e := trrReorder_externalCupProduct I F da db dc d u hu
  rw [hl, hr, externalCupProduct_precomp ℚ l, externalCupProduct_precomp ℚ r] at e
  rw [map_zsmul, ← externalCupProduct_precomp]
  simpa only [u, show (1 : Fin (s + 3)) = (0 : Fin (s + 2)).succ from rfl,
    show (2 : Fin (s + 3)) = (0 : Fin (s + 1)).succ.succ from rfl,
    Fin.cons_zero, Fin.cons_succ, A, B, sign, F] using e.symm

end HodgeAtoms
