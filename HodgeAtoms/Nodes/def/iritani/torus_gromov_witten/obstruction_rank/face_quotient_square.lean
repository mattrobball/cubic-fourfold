module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Naturality of a compatible comparison of cokernels gives the square
between the two quotient maps. -/
theorem cokernel_whisker_square
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian A] [Abelian B]
    {P Q : C ⥤ A} {P' Q' : D ⥤ B} (τ : P ⟶ Q) (σ : P' ⟶ Q')
    (L : C ⥤ D) (R : A ⥤ B)
    (j : Q ⋙ R ≅ L ⋙ Q') (e : L ⋙ cokernel σ ≅ cokernel τ ⋙ R)
    (h : Functor.whiskerLeft L (cokernel.π σ) ≫ e.hom =
        j.inv ≫ Functor.whiskerRight (cokernel.π τ) R)
    {M : C} {N : D} (f : L.obj M ⟶ N) :
    R.map ((cokernel.π τ).app M) ≫ e.inv.app M ≫ (cokernel σ).map f =
      (j.hom.app M ≫ Q'.map f) ≫ (cokernel.π σ).app N := by
  have w : (cokernel.π σ).app (L.obj M) ≫ e.hom.app M =
      j.inv.app M ≫ R.map ((cokernel.π τ).app M) := congrArg (fun a => a.app M) h
  rw [Category.assoc, (cokernel.π σ).naturality]
  have hw : j.hom.app M ≫ (cokernel.π σ).app (L.obj M) =
      R.map ((cokernel.π τ).app M) ≫ e.inv.app M := by
    apply (cancel_mono (e.hom.app M)).mp
    rw [Category.assoc, w, ← Category.assoc, j.hom_inv_id_app, Category.id_comp,
      Category.assoc, e.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [← Category.assoc, ← hw, Category.assoc]

end HodgeAtoms.Stack
