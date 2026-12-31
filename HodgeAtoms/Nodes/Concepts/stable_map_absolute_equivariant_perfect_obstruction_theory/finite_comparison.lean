module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import StacksFrontier.CategoryTheory.Triangulated.HomotopyBoundedInvertibility

public section

open CategoryTheory Limits DerivedCategory

namespace HodgeAtoms

/-- A natural comparison from termwise application to a triangulated functor
is invertible on finite complexes if it is invertible on their terms in every degree. -/
theorem isIso_directImageCochainUnit_of_finite
    {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B]
    (D : A ⥤ B) [D.Additive] (R : DerivedCategory A ⥤ DerivedCategory B)
    [R.CommShift ℤ] [R.IsTriangulated]
    (ρ : D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⟶ Q ⋙ R)
    (P : A → Prop)
    (hs : ∀ (i : ℤ) (E : A), P E → IsIso (ρ.app ((CochainComplex.singleFunctor A i).obj E)))
    (K : CochainComplex A ℤ) (hp : ∀ i, P (K.X i))
    (hk : {i : ℤ | ¬ IsZero (K.X i)}.Finite) : IsIso (ρ.app K) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let F := D.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh
  let G := Qh ⋙ R
  let e : q ⋙ F ≅ D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (D.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (quotientCompQhIso B)
  let f : q ⋙ G ≅ Q ⋙ R :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (quotientCompQhIso A) R
  let T := (Functor.whiskeringLeft _ _ (DerivedCategory B)).obj q
  let α : F ⟶ G := T.preimage (e.hom ≫ ρ ≫ f.inv)
  have ha (X : CochainComplex A ℤ) :
      α.app (q.obj X) = e.hom.app X ≫ ρ.app X ≫ f.inv.app X :=
    NatTrans.congr_app (T.map_preimage (X := F) (Y := G) (e.hom ≫ ρ ≫ f.inv)) X
  have hi : IsIso (α.app (q.obj K)) := by
    refine Stacks.CategoryTheory.HomotopyBoundedInvertibility.isIso_app_quotient_of_finite
      F G α P ?_ K hp hk
    intro i E hE
    change IsIso (α.app (q.obj ((CochainComplex.singleFunctor A i).obj E)))
    rw [ha]
    have := hs i E hE
    infer_instance
  rw [ha] at hi
  have he : ρ.app K = e.inv.app K ≫ (e.hom.app K ≫ ρ.app K ≫ f.inv.app K) ≫ f.hom.app K := by
    simp
  rw [he]
  infer_instance

end HodgeAtoms
