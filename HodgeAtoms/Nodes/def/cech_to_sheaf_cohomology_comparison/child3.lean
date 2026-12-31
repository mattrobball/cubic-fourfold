module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The canonical degreewise bidegree-summand comparison morphism from the extended
natural-number-indexed total Čech-resolution complex to the integer-indexed total
Čech-resolution complex, defined in each nonnegative degree `k` on the `(p, q)` summand
by the inverse of the canonical resolution-extension and Čech-extension identifications
followed by the native total-complex summand inclusion. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.child3"]
noncomputable def cechToSheafCohomologyComparison_total_extend_hom_f
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (z : ℤ) :
    letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) := {
      π := fun ⟨p, q⟩ => p + q
      ε₁ := fun _ => 1
      ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
      rel₁ := by
        intro p p' h q
        change p + 1 = p' at h
        change p + q + 1 = p' + q
        omega
      rel₂ := by
        intro p q q' h
        change q + 1 = q' at h
        change p + q + 1 = p + q'
        omega
      ε₂_ε₁ h₁ _ := by
        dsimp [ComplexShape.up] at h₁
        subst_vars
        simp [pow_succ] }
    letI : (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
      map_zero F G := by
        change (CategoryTheory.cechComplexFunctor U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
            (0 : F ⟶ G)) = 0
        apply HomologicalComplex.hom_ext
        intro n
        apply Limits.Pi.hom_ext
        intro t
        simp only [CategoryTheory.cechComplexFunctor,
          CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
        change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
        rw [Limits.Pi.map_π]
        simp
        exact zero_comp.symm }
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms A U
    let T_ℕ := (HomologicalComplex₂.flip
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj R.cocomplex)).total (ComplexShape.up ℕ)
    let T_ℤ := (HomologicalComplex₂.flip
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (R.cocomplex.extend ComplexShape.embeddingUpNat))).total (ComplexShape.up ℤ)
    (T_ℕ.extend ComplexShape.embeddingUpNat).X z ⟶ T_ℤ.X z :=
  letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) := {
    π := fun ⟨p, q⟩ => p + q
    ε₁ := fun _ => 1
    ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
    rel₁ := by
      intro p p' h q
      change p + 1 = p' at h
      change p + q + 1 = p' + q
      omega
    rel₂ := by
      intro p q q' h
      change q + 1 = q' at h
      change p + q + 1 = p + q'
      omega
    ε₂_ε₁ h₁ _ := by
      dsimp [ComplexShape.up] at h₁
      subst_vars
      simp [pow_succ] }
  letI : (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
    map_zero F G := by
      change (CategoryTheory.cechComplexFunctor U).map
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
          (0 : F ⟶ G)) = 0
      apply HomologicalComplex.hom_ext
      intro n
      apply Limits.Pi.hom_ext
      intro t
      simp only [CategoryTheory.cechComplexFunctor,
        CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
      change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
      rw [Limits.Pi.map_π]
      simp
      exact zero_comp.symm }
  let C_ℕ :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U
  let C_U :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
  letI : C_U.PreservesZeroMorphisms :=
    cechResolutionAugmentation_preservesZeroMorphisms A U
  let B_ℕ := HomologicalComplex₂.flip
    (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex)
  let B_ℤ := HomologicalComplex₂.flip
    ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (R.cocomplex.extend ComplexShape.embeddingUpNat))
  let T_ℕ := B_ℕ.total (ComplexShape.up ℕ)
  match z with
  | Int.negSucc _ => 0
  | Int.ofNat k =>
      (T_ℕ.extendXIso ComplexShape.embeddingUpNat (i' := Int.ofNat k) (i := k) (by simp)).hom ≫
        B_ℕ.totalDesc (fun p q hpq =>
          (C_ℕ.map (R.cochainComplexXIso (Int.ofNat q) q (by simp)).inv).f p ≫
            ((C_ℕ.obj (R.cochainComplex.X (Int.ofNat q))).extendXIso
              ComplexShape.embeddingUpNat (i' := Int.ofNat p) (i := p) (by simp)).inv ≫
            B_ℤ.ιTotal (ComplexShape.up ℤ) (Int.ofNat p) (Int.ofNat q) (Int.ofNat k)
              (by change (p : ℤ) + (q : ℤ) = (k : ℤ); exact congrArg Nat.cast hpq))

end HodgeAtoms

end
