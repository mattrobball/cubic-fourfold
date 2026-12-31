module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence

/-! # Universal maps over an object, transported along equivalences -/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Let `S : V ⥤ W` and `E : A ⥤ Q` be equivalences intertwining `q : V ⥤ A` with `c : W ⥤ Q`.
A map `c z' ⟶ c (S x)` through which all such maps factor uniquely gives a map `q v' ⟶ q x` with
the same property. -/
theorem exists_universal_map_of_equivalences {V : Type u₁} {W : Type u₂} {A : Type u₃}
    {Q : Type u₄} [Category.{v₁} V] [Category.{v₂} W] [Category.{v₃} A] [Category.{v₄} Q]
    (q : V ⥤ A) (c : W ⥤ Q) (S : V ⥤ W) (E : A ⥤ Q) [S.IsEquivalence] [E.IsEquivalence]
    (e : q ⋙ E ≅ S ⋙ c) (x : V) (z' : W) (p' : c.obj z' ⟶ c.obj (S.obj x))
    (h : ∀ (z : W) (p : c.obj z ⟶ c.obj (S.obj x)), ∃! n : z ⟶ z', c.map n ≫ p' = p) :
    ∃ (y : V) (i : S.obj y ≅ z') (r : q.obj y ⟶ q.obj x),
      E.map r ≫ e.hom.app x = e.hom.app y ≫ c.map i.hom ≫ p' ∧
      ∀ (v : V) (p : q.obj v ⟶ q.obj x), ∃! n : v ⟶ y, q.map n ≫ r = p := by
  let y := S.objPreimage z'
  let i : S.obj y ≅ z' := S.objObjPreimageIso z'
  let r : q.obj y ⟶ q.obj x := E.preimage (e.hom.app y ≫ c.map i.hom ≫ p' ≫ e.inv.app x)
  have hr : E.map r ≫ e.hom.app x = e.hom.app y ≫ c.map i.hom ≫ p' := by
    rw [E.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    simp
  have key (v : V) (p : q.obj v ⟶ q.obj x) (n : v ⟶ y) : q.map n ≫ r = p ↔
      c.map (S.map n ≫ i.hom) ≫ p' = e.inv.app v ≫ E.map p ≫ e.hom.app x := by
    have hn : E.map (q.map n) ≫ e.hom.app y = e.hom.app v ≫ c.map (S.map n) :=
      e.hom.naturality n
    have h1 : e.hom.app v ≫ c.map (S.map n ≫ i.hom) ≫ p' = E.map (q.map n ≫ r) ≫ e.hom.app x := by
      rw [E.map_comp, Category.assoc, hr, ← Category.assoc, ← Category.assoc, hn, c.map_comp]
      simp only [Category.assoc]
    rw [← cancel_epi (e.hom.app v), h1, Iso.hom_inv_id_app_assoc, cancel_mono]
    exact ⟨fun hh => by rw [hh], fun hh => E.map_injective hh⟩
  refine ⟨y, i, r, hr, fun v p => ?_⟩
  obtain ⟨m, hm, hmu⟩ := h (S.obj v) (e.inv.app v ≫ E.map p ≫ e.hom.app x)
  refine ⟨S.preimage (m ≫ i.inv), (key v p _).2 ?_, fun n hn => S.map_injective ?_⟩
  · simpa using hm
  · have h2 := hmu _ ((key v p n).1 hn)
    rw [S.map_preimage, ← h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
