module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child1
import all HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child1

public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The forward morphism of `cechToSheafCohomologyComparison_total_homology_iso`
is the homology map induced by the inverse of the complex isomorphism built from
`cechToSheafCohomologyComparison_total_extend_hom_f` (whose components are
isomorphisms and which commutes with the differentials by
`cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso`), followed by
the forward morphism of the extension homology isomorphism. -/
theorem cechToSheafCohomologyComparison_total_homology_iso_hom
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (n : ℕ) :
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
    let _T_ℤ := (HomologicalComplex₂.flip
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (R.cocomplex.extend ComplexShape.embeddingUpNat))).total (ComplexShape.up ℤ)
    letI : ∀ z : ℤ, CategoryTheory.IsIso
        (cechToSheafCohomologyComparison_total_extend_hom_f X A U R z) :=
      (cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso X A U R).2
    (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom =
      HomologicalComplex.homologyMap
          (HomologicalComplex.Hom.isoOfComponents
            (fun z => asIso
              (cechToSheafCohomologyComparison_total_extend_hom_f X A U R z))
            (fun i j hij =>
              (cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso
                X A U R).1 i j hij)).inv (n : ℤ) ≫
        (T_ℕ.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom := by
  rfl

end HodgeAtoms
