module
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Change the middle summand of the marked triangle to the one cut out
by the same projector on sections. The restricted arrow lands in the
given domain weight. -/
theorem bigJFixed_series_triangle {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {A B D U V X : C}
    (P : Retract U B) (L : Retract V B) (T : Retract X D)
    (eq : L.r ≫ L.i = P.r ≫ P.i) (b : B ⟶ D)
    (hb : b ≫ T.r ≫ T.i = P.r ≫ P.i ≫ b)
    {a : A ⟶ U} {δ : X ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk a (P.i ≫ b ≫ T.r) δ ∈ distTriang C) :
    L.i ≫ b ≫ T.r ≫ T.i = L.i ≫ b ∧
      ∃ (f : A ⟶ V) (d : X ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk f (L.i ≫ b ≫ T.r) d ∈ distTriang C := by
  have hi : L.i ≫ P.r ≫ P.i = L.i := by
    rw [← eq,← Category.assoc,Retract.retract,Category.id_comp]
  have hj : P.i ≫ L.r ≫ L.i = P.i := by
    rw [eq,← Category.assoc,Retract.retract,Category.id_comp]
  let e : V ≅ U :=
    { hom := L.i ≫ P.r
      inv := P.i ≫ L.r
      hom_inv_id := by rw [Category.assoc,← Category.assoc P.r,← Category.assoc,hi,Retract.retract]
      inv_hom_id := by rw [Category.assoc,← Category.assoc L.r,← Category.assoc,hj,Retract.retract] }
  refine ⟨by rw [hb,reassoc_of% hi],a ≫ e.inv,δ,?_⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp only [Iso.refl_hom,Category.comp_id]
    change L.i ≫ b ≫ T.r = (L.i ≫ P.r) ≫ P.i ≫ b ≫ T.r
    rw [Category.assoc,reassoc_of% hi]
  · simp

end HodgeAtoms.Stack
