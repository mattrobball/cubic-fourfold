module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation_sourceRow_comm

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {X : Type} [TopologicalSpace X] (ι : Type)
  (U : ι → TopologicalSpace.Opens X)
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})



/-- The Čech cochain map induced by the actual injective-resolution augmentation `R.ι`.
Its degree-`p` component applies the Čech map of `R.ι.f 0` and includes it in the
`(p,0)` summand. The native flipped total has differential `d_Cech + (-1)^p d_I`.
All composite conveniences are local; the bicomplex, extension and total maps are native. -/
@[blueprint "def.cech_resolution_augmentation"]
noncomputable def cechResolutionAugmentation (R : CategoryTheory.InjectiveResolution F) :
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms ι U
    C_U.obj F ⟶
      (HomologicalComplex₂.flip
        ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (R.cocomplex.extend ComplexShape.embeddingUpNat))).total (ComplexShape.up ℤ) := by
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
  let sourceRow : C_U.obj F ⟶ B₀.total (ComplexShape.up ℤ) :=
    { f := fun n =>
        (C_U.mapIso e).inv.f n ≫ B₀.ιTotal (ComplexShape.up ℤ) n 0 n (by simp)
      comm' := fun i j hij => cechResolutionAugmentation_sourceRow_comm ι U F i j hij }
  exact sourceRow ≫ HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).map
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat)))
    (ComplexShape.up ℤ)

end HodgeAtoms

end
