module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation
import all HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation

public section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {X : Type} [TopologicalSpace X] (ι : Type)
  (U : ι → TopologicalSpace.Opens X)
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})

/-- The degree-`p` component of the Čech resolution augmentation at a natural
Čech degree `p` is the source-row component (the inverse extension identification
followed by inclusion in the `(p, 0)` summand of the source bicomplex) followed
by the degree-`p` component of the total map induced by the augmentation `R.ι`. -/
theorem cechResolutionAugmentation_f_nat (R : CategoryTheory.InjectiveResolution F)
    (p : ℕ) :
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms ι U
    let S := ((CochainComplex.single₀
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})).obj F).extend
        ComplexShape.embeddingUpNat
    let B₀ := HomologicalComplex₂.flip
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj S)
    let e : S.X 0 ≅ F := HomologicalComplex.extendXIso
      ((CochainComplex.single₀
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})).obj F)
      ComplexShape.embeddingUpNat (i' := 0) (i := 0) rfl
    (cechResolutionAugmentation ι U F R).f (p : ℤ) =
      (C_U.mapIso e).inv.f (p : ℤ) ≫
        B₀.ιTotal (ComplexShape.up ℤ) (p : ℤ) 0 (p : ℤ) (by simp) ≫
          (HomologicalComplex₂.total.map
            ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
              (ComplexShape.up ℤ)).map
              ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
                (HomologicalComplex.extendMap R.ι
                  ComplexShape.embeddingUpNat))) (ComplexShape.up ℤ)).f (p : ℤ) := by
  simp [cechResolutionAugmentation]

end HodgeAtoms
