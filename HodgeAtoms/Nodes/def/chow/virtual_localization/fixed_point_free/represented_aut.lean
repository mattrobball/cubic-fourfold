module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Endomorphism
import StacksFrontier.CategoryTheory.Monoidal.GroupObjectFromHoms

public section

open CategoryTheory Opposite
open scoped MonObj

namespace HodgeAtoms

/-- If the vertical automorphisms of a family are represented as sets and
pullback along each family arrow is unique, the representing object carries
a group law with the prescribed multiplication on points. -/
theorem exists_grpObj_of_represented_aut
    {C D J : Type*} [Category* C] [CartesianMonoidalCategory C] [Category* D] [Category* J]
    (B : Cᵒᵖ ⥤ D) (P : D ⥤ J) (E : C)
    (a : ∀ W : C, (W ⟶ E) → Aut (B.obj (op W)))
    (ha : ∀ W, Function.Injective (a W))
    (hv : ∀ W t, (∃ x, a W x = t) ↔ P.map t.asIso.hom = 𝟙 _)
    (hn : ∀ {W V : C} (f : V ⟶ W) (x : W ⟶ E),
      (a W x).asIso.hom ≫ B.map f.op = B.map f.op ≫ (a V (f ≫ x)).asIso.hom)
    (hc : ∀ {W V : C} (f : V ⟶ W) (x y : V ⟶ E),
      B.map f.op ≫ (a V x).asIso.hom = B.map f.op ≫ (a V y).asIso.hom → x = y) :
    ∃ _inst : GrpObj E, (∀ W, a W 1 = 1) ∧ ∀ W x y, a W (x * y) = a W x * a W y := by
  classical
  have v (W : C) (x : W ⟶ E) := (hv W (a W x)).mp ⟨x, rfl⟩
  have h1 (W : C) : ∃ x, a W x = 1 := (hv W 1).mpr (P.map_id _)
  have hm (W : C) (x y : W ⟶ E) : ∃ z, a W z = a W x * a W y := by
    apply (hv W _).mpr
    rw [Aut.mul_asIso, Iso.trans_hom, P.map_comp, v, v, Category.id_comp]
  have hi (W : C) (x : W ⟶ E) : ∃ z, a W z = (a W x)⁻¹ := by
    apply (hv W _).mpr
    have h := P.map_comp (a W x).asIso.hom (a W x).asIso.inv
    rw [Iso.hom_inv_id, P.map_id, v, Category.id_comp] at h
    exact h.symm
  choose e he using h1
  choose m hm' using hm
  choose i hi' using hi
  have ec {W V : C} (f : V ⟶ W) : f ≫ e W = e V := by
    apply hc f
    rw [← hn, he, he, Aut.one_asIso, Aut.one_asIso, Iso.refl_hom, Iso.refl_hom,
      Category.id_comp, Category.comp_id]
  have mc {W V : C} (f : V ⟶ W) (x y : W ⟶ E) :
      f ≫ m W x y = m V (f ≫ x) (f ≫ y) := by
    apply hc f
    rw [← hn, hm', hm', Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
      Category.assoc, hn, ← Category.assoc, hn, Category.assoc]
  have em (W : C) (x : W ⟶ E) : m W (e W) x = x := by
    apply ha W
    rw [hm', he, one_mul]
  have me (W : C) (x : W ⟶ E) : m W x (e W) = x := by
    apply ha W
    rw [hm', he, mul_one]
  have ma (W : C) (x y z : W ⟶ E) : m W (m W x y) z = m W x (m W y z) := by
    apply ha W
    simp only [hm', mul_assoc]
  have im (W : C) (x : W ⟶ E) : m W (i W x) x = e W := by
    apply ha W
    rw [hm', hi', inv_mul_cancel, he]
  have mi (W : C) (x : W ⟶ E) : m W x (i W x) = e W := by
    apply ha W
    rw [hm', hi', mul_inv_cancel, he]
  refine ⟨Stacks.CategoryTheory.grpObjOfHoms E e m i ec mc em me ma im mi, ?_, ?_⟩
  · intro W
    exact (congrArg (a W) (Stacks.CategoryTheory.grpObjOfHoms_hom_one
      E e m i ec mc em me ma im mi W)).trans (he W)
  · intro W x y
    exact (congrArg (a W) (Stacks.CategoryTheory.grpObjOfHoms_hom_mul
      E e m i ec mc em me ma im mi W x y)).trans (hm' W x y)

end HodgeAtoms
