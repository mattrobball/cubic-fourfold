module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {X : Type} [TopologicalSpace X] (ι : Type)
  (U : ι → TopologicalSpace.Opens X)
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})


/-- The canonical degree-zero source-row inclusions, using the native extension
identification and total-complex summand inclusions, commute with the Čech differential.
The source is the extended single-object complex, so its resolution differential is zero. -/
@[blueprint "change.a2c6e24271deaf89b394b8fa"]
theorem cechResolutionAugmentation_sourceRow_comm :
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
    ∀ (i j : ℤ), (ComplexShape.up ℤ).Rel i j →
      ((C_U.mapIso e).inv.f i ≫ B₀.ιTotal (ComplexShape.up ℤ) i 0 i (by simp)) ≫
          (B₀.total (ComplexShape.up ℤ)).d i j =
        (C_U.obj F).d i j ≫
          ((C_U.mapIso e).inv.f j ≫ B₀.ιTotal (ComplexShape.up ℤ) j 0 j (by simp)) := by
  intro C_U S B₀ e i j hij
  have : C_U.PreservesZeroMorphisms :=
    cechResolutionAugmentation_preservesZeroMorphisms ι U
  have h1 : i + 1 = j := hij
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have hd1 : (C_U.mapIso e).inv.f i ≫ (B₀.d i j).f 0 =
      (C_U.obj F).d i j ≫ (C_U.mapIso e).inv.f j :=
    HomologicalComplex.Hom.comm _ i j
  have hS : S.d 0 1 = 0 :=
    HomologicalComplex.extend_single_d _ _ _ _ _
  have hXd : (B₀.X i).d 0 1 = 0 := by
    have h : (B₀.X i).d 0 1 = (C_U.map (S.d 0 1)).f i := rfl
    rw [h, hS, CategoryTheory.Functor.map_zero]
    rfl
  have hd2zero : B₀.d₂ (ComplexShape.up ℤ) i 0 j = 0 := by
    rw [B₀.d₂_eq (ComplexShape.up ℤ) i h01 j (by simp; omega), hXd]
    simp
  rw [CategoryTheory.Category.assoc, HomologicalComplex₂.total_d,
    CategoryTheory.Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, B₀.d₁_eq (ComplexShape.up ℤ) hij 0 j (by simp),
    hd2zero, add_zero]
  have e₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (i, 0) = 1 := rfl
  rw [e₁, one_smul]
  rw [reassoc_of% hd1]


end HodgeAtoms

end
