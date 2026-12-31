module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {X : Type} [TopologicalSpace X] (ι : Type)
  (U : ι → TopologicalSpace.Opens X)
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})

/-- The native sheaf-to-presheaf, Čech and extension composite sends zero morphisms
of abelian sheaves to zero morphisms of integer-indexed cochain complexes. -/
@[blueprint "change.297f3b09d62831ce2b6a949e"]
theorem cechResolutionAugmentation_preservesZeroMorphisms :
    (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}).PreservesZeroMorphisms := by
  have hCech :
      (CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U).PreservesZeroMorphisms := by
    constructor
    intro P Q
    apply HomologicalComplex.hom_ext
    intro n
    unfold CategoryTheory.cechComplexFunctor
    rw [CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor_map_f]
    simp only [CategoryTheory.Limits.zero_app, HomologicalComplex.zero_f]
    apply CategoryTheory.Limits.Pi.hom_ext
    intro i
    -- The degree-`n` object is the product only after unfolding a semireducible def.
    erw [CategoryTheory.Limits.Pi.map_π, CategoryTheory.Limits.comp_zero,
      CategoryTheory.Limits.zero_comp]
  let := hCech
  exact inferInstance



end HodgeAtoms

end
