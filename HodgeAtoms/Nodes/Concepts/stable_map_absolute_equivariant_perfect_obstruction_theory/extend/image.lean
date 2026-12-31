module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Whiskering

public section
open CategoryTheory
namespace HodgeAtoms

/-- A diagram of tests in the essential image of a chart lifts to the
category of chart objects with all arrows of the ambient category. -/
theorem inducedDiagramOnImage {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (z : C ⥤ D) (i : A ⥤ D) (h : ∀ x, z.essImage (i.obj x)) :
    ∃ (L : A ⥤ InducedCategory D z.obj) (e : L ⋙ inducedFunctor z.obj ≅ i),
      ∀ (a : C ⥤ A) (K : C ⥤ InducedCategory D z.obj)
        (b : a ⋙ i ≅ K ⋙ inducedFunctor z.obj),
        ∃ j : a ⋙ L ≅ K, ∀ x, (j.hom.app x).hom = e.hom.app (a.obj x) ≫ b.hom.app x := by
  let F := inducedFunctor z.obj
  have hs : ∀ x, F.essImage (i.obj x) := h
  let L := Functor.essImage.liftFunctor i F hs
  let e : L ⋙ F ≅ i := Functor.essImage.liftFunctorCompIso i F hs
  refine ⟨L, e, ?_⟩
  intro a K b
  let d : (a ⋙ L) ⋙ F ≅ K ⋙ F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft a e ≪≫ b
  let j : a ⋙ L ≅ K :=
    ((fullyFaithfulInducedFunctor z.obj).whiskeringRight C).preimageIso d
  refine ⟨j, fun x => ?_⟩
  change d.hom.app x = _
  simp [d]

end HodgeAtoms
