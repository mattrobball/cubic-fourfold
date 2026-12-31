module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.cech_open_augmentation_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.cech_column_product_quasi_iso

@[expose] public section

open CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- For a family of opens whose nonempty finite intersections have no higher cohomology for
`F`, and an injective resolution `F → I^•`, each Čech degree `p` of the map from the Čech bicomplex
of `F` (placed in resolution degree `0`) to the Čech bicomplex of `I^•` is a quasi-isomorphism. -/
@[blueprint "cech_column_quasi_iso"]
theorem cechResolution_column_quasiIso
    (X : TopCat.{0}) (I : Type) (U : I → TopologicalSpace.Opens X)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (h_acyclic : ∀ (J : Finset I), J.Nonempty → ∀ (q : ℕ), 0 < q →
      Subsingleton (CategoryTheory.Sheaf.H ((⨅ j ∈ J, U j).sheafRestrict.obj F) q))
    (R : CategoryTheory.InjectiveResolution F) (p : ℤ) :
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms I U
    QuasiIso (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).map
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat))).f p)  := by
  exact cechColumn_quasiIso_of_local X I U F R p (fun n _ a =>
    cechOpenAugmentation_quasiIso X I U F h_acyclic R n a)

end HodgeAtoms
