module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- A composition identity between whiskered transformations lifts degreewise to complexes. -/
theorem mapHomologicalComplex_whisker_comp {A B D E : Type*} [Category A] [Category B]
    [Category D] [Category E]
    [Limits.HasZeroMorphisms A] [Limits.HasZeroMorphisms B]
    [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms E]
    {F : A ⥤ B} {G : A ⥤ D} {H N : A ⥤ E} {L : B ⥤ D} {K : D ⥤ E} {U V : B ⥤ E}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] [N.PreservesZeroMorphisms]
    [L.PreservesZeroMorphisms] [K.PreservesZeroMorphisms]
    [U.PreservesZeroMorphisms] [V.PreservesZeroMorphisms]
    (t : U ≅ V) (s : V ≅ L ⋙ K) (x : F ⋙ L ⟶ G) (y : G ⋙ K ⟶ H)
    (z : F ⋙ U ⟶ N) (a : H ⟶ N)
    (hm : Functor.whiskerLeft F (t.hom ≫ s.hom) ≫ Functor.whiskerRight x K ≫ y ≫ a = z)
    {ι : Type*} (c : ComplexShape ι) (C : HomologicalComplex A c) :
    (NatIso.mapHomologicalComplex t c).hom.app ((F.mapHomologicalComplex c).obj C) ≫
    (Functor.mapHomologicalComplexCompIso s.symm c).inv.app ((F.mapHomologicalComplex c).obj C) ≫
    (K.mapHomologicalComplex c).map (((Functor.mapHomologicalComplexCompIso
      (Iso.refl (F ⋙ L)) c).hom ≫ x.mapHomologicalComplex c).app C) ≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ K)) c).hom ≫
      y.mapHomologicalComplex c).app C ≫ (a.mapHomologicalComplex c).app C =
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ U)) c).hom ≫
      z.mapHomologicalComplex c).app C := by
  apply HomologicalComplex.hom_ext
  intro i
  have hi := NatTrans.congr_app hm (C.X i)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.comp_app, Functor.mapHomologicalComplexCompIso_hom_app_f,
    Functor.mapHomologicalComplexCompIso_inv_app_f, NatIso.mapHomologicalComplex_hom_app_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.symm_inv, Iso.refl_hom, NatTrans.id_app, Category.assoc] at hi ⊢
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact hi

end HodgeAtoms.Stack
