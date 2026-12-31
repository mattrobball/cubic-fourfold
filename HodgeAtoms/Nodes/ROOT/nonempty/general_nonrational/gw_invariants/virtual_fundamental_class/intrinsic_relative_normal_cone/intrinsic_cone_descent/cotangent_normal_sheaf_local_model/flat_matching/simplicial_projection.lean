module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend

public section
open CategoryTheory Limits AlgebraicTopology Opposite

namespace HodgeAtoms.Stack

/-- Restrict a projection in degree zero along a simplicial comparison.
The resulting map kills all boundaries and has the specified value on
the term before extension to integer degrees. -/
theorem simplicialProjection_restrict
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D]
    (F : D ⥤ C) [F.Additive] {X : SimplicialObject C} {Y : SimplicialObject D}
    (e : X ⟶ Y ⋙ F) {G : D} :
    let K := (alternatingFaceMapComplex C).obj X
    let L := (alternatingFaceMapComplex D).obj Y
    let u := ComplexShape.embeddingDownNat
    let h : u.f 0 = 0 := rfl
    ∀ p : (L.extend u).X 0 ⟶ G, (L.extend u).d (-1) 0 ≫ p = 0 →
    ∃ f : (K.extend u).X 0 ⟶ F.obj G,
      (∀ i, (ComplexShape.up ℤ).Rel i 0 → (K.extend u).d i 0 ≫ f = 0) ∧
      (K.extendXIso u h).inv ≫ f =
        e.app (op (SimplexCategory.mk 0)) ≫ F.map ((L.extendXIso u h).inv ≫ p) := by
  intro K L u h p hp
  have h₁ : u.f 1 = -1 := rfl
  let b : K ⟶ (F.mapHomologicalComplex _).obj L :=
    (alternatingFaceMapComplex _).map e ≫
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app Y
  let a := (L.extendXIso u h).inv ≫ p
  have ha : L.d 1 0 ≫ a = 0 := by
    rw [L.extend_d_eq u h₁ h, Category.assoc, Category.assoc] at hp
    exact (cancel_epi (L.extendXIso u h₁).hom).mp (hp.trans comp_zero.symm)
  have hc : K.d 1 0 ≫ b.f 0 = b.f 1 ≫ F.map (L.d 1 0) := (b.comm 1 0).symm
  refine ⟨(K.extendXIso u h).hom ≫ b.f 0 ≫ F.map a, ?_, ?_⟩
  · intro i hi
    change i + 1 = 0 at hi
    obtain rfl : i = -1 := by omega
    rw [K.extend_d_eq u h₁ h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc (K.d 1 0), hc, Category.assoc (b.f 1), ← F.map_comp, ha,
      F.map_zero, comp_zero, comp_zero]
  · rw [Iso.inv_hom_id_assoc]
    change (e.app (op (SimplexCategory.mk 0)) ≫ 𝟙 _) ≫ F.map a = _
    rw [Category.comp_id]

end HodgeAtoms.Stack
