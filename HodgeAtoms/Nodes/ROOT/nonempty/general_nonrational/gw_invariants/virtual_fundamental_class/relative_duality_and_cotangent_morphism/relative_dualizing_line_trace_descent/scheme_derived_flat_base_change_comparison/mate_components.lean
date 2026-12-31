module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.Algebra.Homology.Adjunction
public import Mathlib.Algebra.Homology.Additive

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- Components of the inverse mate of a comparison of right adjoints. -/
theorem mateEquiv_symm_app_eq (β : TwoSquare R₁ H G R₂) (X : C) :
    ((mateEquiv adj₁ adj₂).symm β).app X =
      L₂.map (G.map (adj₁.unit.app X)) ≫ L₂.map (β.app (L₁.obj X)) ≫
        adj₂.counit.app (H.obj (L₁.obj X)) := by
  simp [mateEquiv]

/-- The mate of a comparison of left adjoints is characterized by the counits. -/
theorem map_mateEquiv_app_counit (α : TwoSquare G L₁ L₂ H) (Y : D) :
    L₂.map ((mateEquiv adj₁ adj₂ α).app Y) ≫ adj₂.counit.app (H.obj Y) =
      α.app (R₁.obj Y) ≫ H.map (adj₁.counit.app Y) := by
  simpa using mateEquiv_counit adj₁ adj₂ α Y

/-- A transpose formula for functors of additive categories holds on complexes. -/
theorem mapHomologicalComplex_transpose
    {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    {A' : Type u₃} [Category.{v₃} A'] [Preadditive A']
    {B' : Type u₄} [Category.{v₄} B'] [Preadditive B']
    {P : A ⥤ B} {Q : B ⥤ A} (adj : P ⊣ Q) [P.Additive] [Q.Additive]
    {P' : A' ⥤ B'} {Q' : B' ⥤ A'} (adj' : P' ⊣ Q') [P'.Additive] [Q'.Additive]
    {H₁ : A ⥤ A'} {H₂ : B ⥤ B'} [H₁.Additive] [H₂.Additive]
    (β : Q ⋙ H₁ ≅ H₂ ⋙ Q') (t : H₁ ⋙ P' ⟶ P ⋙ H₂)
    (ht : ∀ M, t.app M = P'.map (H₁.map (adj.unit.app M)) ≫ P'.map (β.hom.app (P.obj M)) ≫
      adj'.counit.app (H₂.obj (P.obj M)))
    {ι : Type*} (c : ComplexShape ι) (K : HomologicalComplex A c) :
    (NatTrans.mapHomologicalComplex t c).app K =
      (P'.mapHomologicalComplex c).map ((H₁.mapHomologicalComplex c).map
          ((adj.mapHomologicalComplex c).unit.app K)) ≫
        (P'.mapHomologicalComplex c).map
          ((Functor.mapHomologicalComplexCompIso β c ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (H₂ ⋙ Q')) c).symm).hom.app
              ((P.mapHomologicalComplex c).obj K)) ≫
        (adj'.mapHomologicalComplex c).counit.app
          ((H₂.mapHomologicalComplex c).obj ((P.mapHomologicalComplex c).obj K)) := by
  ext i
  simp [ht]

end HodgeAtoms
