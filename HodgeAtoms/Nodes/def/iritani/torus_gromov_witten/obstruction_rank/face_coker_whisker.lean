module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Compare the two termwise cokernels in a square commuting up to
natural isomorphisms, retaining the comparison of quotient maps. -/
theorem cokernel_iso_of_whisker
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian A] [Abelian B]
    {P Q : C ⥤ A} {P' Q' : D ⥤ B} (τ : P ⟶ Q) (σ : P' ⟶ Q')
    (L : C ⥤ D) (R : A ⥤ B) [R.PreservesZeroMorphisms] [PreservesFiniteColimits R]
    (i : L ⋙ P' ≅ P ⋙ R) (j : Q ⋙ R ≅ L ⋙ Q')
    (h : Functor.whiskerLeft L σ = i.hom ≫ Functor.whiskerRight τ R ≫ j.hom) :
    ∃ e : L ⋙ cokernel σ ≅ cokernel τ ⋙ R,
      Functor.whiskerLeft L (cokernel.π σ) ≫ e.hom =
        j.inv ≫ Functor.whiskerRight (cokernel.π τ) R := by
  let F := (Functor.whiskeringLeft C D B).obj L
  let G := (Functor.whiskeringRight C A B).obj R
  have hw : F.map σ ≫ j.inv = i.hom ≫ G.map τ := by
    change Functor.whiskerLeft L σ ≫ j.inv = i.hom ≫ Functor.whiskerRight τ R
    rw [h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let a := PreservesCokernel.iso F σ
  let b := PreservesCokernel.iso G τ
  let c := cokernel.mapIso (F.map σ) (G.map τ) i j.symm hw
  refine ⟨a ≪≫ c ≪≫ b.symm, ?_⟩
  change F.map (cokernel.π σ) ≫ a.hom ≫ c.hom ≫ b.inv = j.inv ≫ G.map (cokernel.π τ)
  have ha : F.map (cokernel.π σ) ≫ a.hom = cokernel.π (F.map σ) :=
    PreservesCokernel.π_iso_hom F σ
  have hb : G.map (cokernel.π τ) ≫ b.hom = cokernel.π (G.map τ) :=
    PreservesCokernel.π_iso_hom G τ
  have hc : cokernel.π (F.map σ) ≫ c.hom = j.inv ≫ cokernel.π (G.map τ) := by
    simp [c, cokernel.map]
  rw [← Category.assoc, ha, ← Category.assoc, hc, ← hb,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
