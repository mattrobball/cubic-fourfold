module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.resolution_augmentation_homology_iso
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

open CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- For every topological space `X`, every finite type `I`, every open cover
`U : I → TopologicalSpace.Opens X` with `⋃ᵢ U_i = X`, and every sheaf `F` of abelian groups on `X`,
assume that for every nonempty finite subset `J` of `I` and every `q > 0` the sheaf cohomology
`H^q(W_J, F|W_J)` is zero, where `W_J = ⋂_{j∈J} U_j` (empty opens contribute zero). Then, for every
`n ∈ ℕ`, the canonical comparison `c^n_(U,F)` of `def.cech_to_sheaf_cohomology_comparison`, from the
degree-`n` `HomologicalComplex.homology` of the existing full complex
`(CategoryTheory.cechComplexFunctor U).obj F.obj` to the existing `CategoryTheory.Sheaf.H F n`, is
an isomorphism of abelian groups. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism"]
theorem acyclic_cover_comparison_isomorphism
    (X : TopCat.{0}) (I : Type) [Fintype I] (U : I → TopologicalSpace.Opens X)
    (hU : TopologicalSpace.IsOpenCover U)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (h_acyclic : ∀ (J : Finset I), J.Nonempty → ∀ (q : ℕ), 0 < q →
      Subsingleton (CategoryTheory.Sheaf.H ((⨅ j ∈ J, U j).sheafRestrict.obj F) q))
    (n : ℕ) :
    Function.Bijective (HodgeAtoms.cechToSheafCohomologyComparison X I U hU F n) := by
  let R := CategoryTheory.injectiveResolution F
  have hb := cechResolutionAugmentation_homology_isIso X I U F h_acyclic R (n : ℤ)
  let Cnat := CategoryTheory.sheafToPresheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
    CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
      (A := AddCommGrpCat.{0}) U
  let Hb := ((Cnat.obj F).extendHomologyIso ComplexShape.embeddingUpNat
      (j := n) (j' := (n : ℤ)) rfl).inv ≫
    HomologicalComplex.homologyMap (cechResolutionAugmentation I U F R) (n : ℤ) ≫
    (cechToSheafCohomologyComparison_total_homology_iso X I U R n).hom
  haveI : IsIso (HomologicalComplex.homologyMap
      (restrictionAugmentation X I U R.cocomplex) n) :=
    restrictionAugmentationQuasiIsomorphism X I U hU F R n
  let HaInv := (asIso (HomologicalComplex.homologyMap
    (restrictionAugmentation X I U R.cocomplex) n)).inv
  let κ := Classical.choose
    (mathlib_sheaf_h_derived_sections
      (Opens.grothendieckTopology X) CategoryTheory.Limits.isTerminalTop) F R n
  let m := Hb ≫ HaInv ≫
    (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom
  letI : IsIso (HomologicalComplex.homologyMap
      (cechResolutionAugmentation I U F R) (n : ℤ)) := hb
  have hIsoHb : IsIso Hb := by
    dsimp [Hb]
    infer_instance
  have hIsoHaInv : IsIso HaInv := by
    dsimp [HaInv]
    infer_instance
  have hIsoGlobalSections : IsIso
      (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom := by
    exact (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).isIso_hom
  have hIsoTail : IsIso (HaInv ≫
      (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom) := by
    exact IsIso.comp_isIso' hIsoHaInv hIsoGlobalSections
  have hIsoM : IsIso m := by
    dsimp [m]
    exact IsIso.comp_isIso' hIsoHb hIsoTail
  letI : IsIso m := hIsoM
  change Function.Bijective (fun x => κ.symm (m.hom x))
  exact (AddEquiv.bijective κ.symm).comp (ConcreteCategory.bijective_of_isIso m)

end HodgeAtoms

end
