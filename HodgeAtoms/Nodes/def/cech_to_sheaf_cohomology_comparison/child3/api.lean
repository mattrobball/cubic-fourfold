module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child3
import all HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child3

public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The `(p, 0)` summand inclusion of the natural-number-indexed total
Čech-resolution complex, followed by the inverse extension identification and
the degree-`p` component of
`cechToSheafCohomologyComparison_total_extend_hom_f`, is the composite of the
two index identifications on the `(p, 0)` summand (the inverse Čech map of the
resolution identification at `0`, followed by the inverse extension
identification) with the `(p, 0)` summand inclusion of the integer-indexed
total complex. -/
theorem cechToSheafCohomologyComparison_total_extend_hom_f_iTotal_zero
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (p : ℕ) :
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
    B_ℕ.ιTotal (ComplexShape.up ℕ) p 0 p (by rfl) ≫
        (T_ℕ.extendXIso ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl).inv ≫
          cechToSheafCohomologyComparison_total_extend_hom_f X A U R (p : ℤ) =
      ((C_ℕ.map (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv).f p ≫
        ((C_ℕ.obj (R.cochainComplex.X (0 : ℤ))).extendXIso
          ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl).inv) ≫
        B_ℤ.ιTotal (ComplexShape.up ℤ) (p : ℤ) 0 (p : ℤ) (by simp) := by
  simp [cechToSheafCohomologyComparison_total_extend_hom_f,
    HomologicalComplex₂.ι_totalDesc]
  exact (Category.assoc _ _ _).symm

end HodgeAtoms
