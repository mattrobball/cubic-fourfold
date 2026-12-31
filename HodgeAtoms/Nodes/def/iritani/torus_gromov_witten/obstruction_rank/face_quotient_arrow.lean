module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A presentation of a differential by an arrow suffices to test invertibility
on the termwise cokernel of a natural transformation. -/
theorem isIso_cokernel_d_of_arrow
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {P Q : C ⥤ D} [P.Additive] [Q.Additive] (τ : P ⟶ Q)
    (K : CochainComplex C ℤ) {A B : C} (m : A ⟶ B)
    (a : K.X 0 ≅ A) (b : K.X 1 ≅ B)
    (h : K.d 0 1 ≫ b.hom = a.hom ≫ m) (hm : IsIso ((cokernel τ).map m)) :
    IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K)).d 0 1) := by
  let f := (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K
  let e (i : ℤ) : (cokernel f).X i ≅ (cokernel τ).obj (K.X i) :=
    PreservesCokernel.iso (HomologicalComplex.eval D (ComplexShape.up ℤ) i) f ≪≫
      (PreservesCokernel.iso ((evaluation C D).obj (K.X i)) τ).symm
  have he (i : ℤ) : (cokernel.π τ).app (K.X i) ≫ (e i).inv = (cokernel.π f).f i := by
    let u : (cokernel τ).obj (K.X i) ≅ cokernel (f.f i) :=
      PreservesCokernel.iso ((evaluation C D).obj (K.X i)) τ
    let v : (cokernel f).X i ≅ cokernel (f.f i) :=
      PreservesCokernel.iso (HomologicalComplex.eval D (ComplexShape.up ℤ) i) f
    have hu : (cokernel.π τ).app (K.X i) ≫ u.hom = cokernel.π (f.f i) :=
      PreservesCokernel.π_iso_hom ((evaluation C D).obj (K.X i)) τ
    have hv : (cokernel.π f).f i ≫ v.hom = cokernel.π (f.f i) :=
      PreservesCokernel.π_iso_hom (HomologicalComplex.eval D (ComplexShape.up ℤ) i) f
    change (cokernel.π τ).app (K.X i) ≫ u.hom ≫ v.inv = _
    rw [← Category.assoc, hu, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hd : IsIso ((cokernel τ).map (K.d 0 1)) := by
    have heq : K.d 0 1 = (a.hom ≫ m) ≫ b.inv := by
      rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq, Functor.map_comp, Functor.map_comp]
    infer_instance
  change IsIso ((cokernel f).d 0 1)
  have hw : (e 0).inv ≫ (cokernel f).d 0 1 = (cokernel τ).map (K.d 0 1) ≫ (e 1).inv := by
    have epi : Epi ((cokernel.π τ).app (K.X 0)) := by
      change Epi (((evaluation C D).obj (K.X 0)).map (cokernel.π τ))
      infer_instance
    apply (cancel_epi ((cokernel.π τ).app (K.X 0))).mp
    rw [← Category.assoc, ← Category.assoc _ ((cokernel τ).map _),
      ← (cokernel.π τ).naturality, Category.assoc (Q.map _)]
    rw [he, he]
    exact (cokernel.π f).comm 0 1
  have hh : (cokernel f).d 0 1 = (e 0).hom ≫ (cokernel τ).map (K.d 0 1) ≫ (e 1).inv := by
    rw [← hw, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [hh]
  infer_instance

end HodgeAtoms.Stack
