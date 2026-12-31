module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Basic.ExistsUnique

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Isomorphisms of ordered pieces preserving both sides of each node
glue uniquely, intertwining the maps even under a change of target. -/
theorem bigJFixed_clutch_iso {S V V' Q Q' : Scheme.{0}} {n : ℕ}
    {X Y : Fin (n+1) → Scheme.{0}}
    (s : Fin n → (S ⟶ X 0)) (t : ∀ w : Fin n, S ⟶ X w.succ)
    (s' : Fin n → (S ⟶ Y 0)) (t' : ∀ w : Fin n, S ⟶ Y w.succ)
    (ι : ∀ i, X i ⟶ Q) (j : ∀ i, Y i ⟶ Q')
    (hi : ∀ w, s w ≫ ι 0 = t w ≫ ι w.succ)
    (hj : ∀ w, s' w ≫ j 0 = t' w ≫ j w.succ)
    (hQ : ∀ (Z : Scheme.{0}) (a : ∀ i, X i ⟶ Z), (∀ w, s w ≫ a 0 = t w ≫ a w.succ) →
      ∃! b : Q ⟶ Z, ∀ i, ι i ≫ b = a i)
    (hQ' : ∀ (Z : Scheme.{0}) (a : ∀ i, Y i ⟶ Z), (∀ w, s' w ≫ a 0 = t' w ≫ a w.succ) →
      ∃! b : Q' ⟶ Z, ∀ i, j i ≫ b = a i)
    (F : Q ⟶ V) (G : Q' ⟶ V') (u : V ⟶ V')
    (e : ∀ i, X i ≅ Y i)
    (hs : ∀ w, s w ≫ (e 0).hom = s' w) (ht : ∀ w, t w ≫ (e w.succ).hom = t' w)
    (hf : ∀ i, ι i ≫ F ≫ u = (e i).hom ≫ j i ≫ G) :
    ∃! E : Q ≅ Q', (∀ i, ι i ≫ E.hom = (e i).hom ≫ j i) ∧ E.hom ≫ G = F ≫ u := by
  have ha := hQ Q' (fun i => (e i).hom ≫ j i) (by
    intro w
    rw [← Category.assoc, hs, ← Category.assoc, ht, hj])
  obtain ⟨a, h⟩ := ha.exists
  obtain ⟨b, hb⟩ := (hQ' Q (fun i => (e i).inv ≫ ι i) (by
    intro w
    rw [← Category.assoc, (e 0).comp_inv_eq.mpr (hs w).symm,
      ← Category.assoc, (e w.succ).comp_inv_eq.mpr (ht w).symm, hi])).exists
  have hab : a ≫ b = 𝟙 Q := by
    refine (hQ Q ι hi).unique ?_ (fun i => Category.comp_id _)
    intro i
    rw [← Category.assoc, h, Category.assoc, hb, Iso.hom_inv_id_assoc]
  have hba : b ≫ a = 𝟙 Q' := by
    refine (hQ' Q' j hj).unique ?_ (fun i => Category.comp_id _)
    intro i
    rw [← Category.assoc, hb, Category.assoc, h, Iso.inv_hom_id_assoc]
  refine ⟨⟨a, b, hab, hba⟩, ⟨h, ?_⟩, fun E hE => Iso.ext (ha.unique hE.1 h)⟩
  change a ≫ G = F ≫ u
  refine (hQ V' (fun i => ι i ≫ F ≫ u) (by
    intro w
    rw [← Category.assoc, hi, Category.assoc])).unique ?_ (fun _ => rfl)
  intro i
  rw [← Category.assoc, h, Category.assoc, hf]

end HodgeAtoms
