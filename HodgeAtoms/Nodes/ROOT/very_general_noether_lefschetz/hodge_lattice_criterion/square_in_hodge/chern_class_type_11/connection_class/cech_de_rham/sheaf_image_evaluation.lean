module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections_public.mathlib_sheaf_h_derived_sections
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import StacksFrontier.Homology.HomComplex.RHom
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_alpha_identity

public section

open CategoryTheory Limits Opposite TopologicalSpace
open CochainComplex.HomComplex

namespace HodgeAtoms

/-- Evaluate the degree-two derived-sections comparison on a class given by
precomposition with the lifted-integer identification and postcomposition with t. -/
theorem cechDeRham_sheafEvaluation (X : TopCat.{0})
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} (R : InjectiveResolution F)
    {S : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ}
    (t : S ⟶ R.cochainComplex)
    (σ : (Sheaf.H F 2 : Type))
    (z : Cocycle (TopCat.Sheaf.integerConstantSingleComplex X) S (2 : ℤ))
    (v : (TopCat.Sheaf.globalSectionsComplexInt X S).homology ((2 : ℕ) : ℤ))
    (hz : CohomologyClass.mk z =
      homologyAddEquiv (TopCat.Sheaf.integerConstantSingleComplex X) S ((2 : ℕ) : ℤ)
        ((HomologicalComplex.homologyMapIso (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X S)
          ((2 : ℕ) : ℤ)).symm.addCommGroupIsoToAddEquiv v))
    (hext : R.extEquivCohomologyClass σ =
      Stacks.cohomologyClassPrecomp ((CochainComplex.singleFunctor _ 0).map
        ((TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom))
        R.cochainComplex ((2 : ℕ) : ℤ)
        (Stacks.cohomologyClassPostcomp (TopCat.Sheaf.integerConstantSingleComplex X) t
          ((2 : ℕ) : ℤ) (CohomologyClass.mk z))) :
    (Classical.choose (mathlib_sheaf_h_derived_sections.{0,0,0}
      (Opens.grothendieckTopology X) isTerminalTop)) F R 2 σ =
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
          (ComplexShape.up ℤ)).map t) ((2 : ℕ) : ℤ)
        v := by
  obtain ⟨η, hη, hκ⟩ := (Classical.choose_spec
    (mathlib_sheaf_h_derived_sections.{0,0,0}
      (Opens.grothendieckTopology X) isTerminalTop)).1
  let u : AddCommGrpCat.of (ULift ℤ) ⟶ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let i := (TopCat.Sheaf.constantFunctor X).map u
  have hi (G : TopCat.Sheaf AddCommGrpCat.{0} X)
      (φ : TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) ⟶ G) :
      η.hom.app G (i ≫ φ) =
        (TopCat.Sheaf.integerConstantHomIsoGlobalSectionsFunctor X).hom.app G φ := by
    rw [hη]
    let adj := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop
    have h := adj.homEquiv_naturality_left u φ
    exact ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
  rw [hκ F R 2, AddEquiv.trans_apply, InjectiveResolution.extAddEquivCohomologyClass_apply,
    hext, AddEquiv.trans_apply]
  have ha := alphaIdentity i t (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X)
    η (TopCat.Sheaf.integerConstantHomIsoGlobalSectionsFunctor X) hi z

  refine ha.trans ?_
  let a := homologyAddEquiv (TopCat.Sheaf.integerConstantSingleComplex X) S ((2 : ℕ) : ℤ)
  let b := (HomologicalComplex.homologyMapIso
    (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X S) ((2 : ℕ) : ℤ)).addCommGroupIsoToAddEquiv
  have hv : a.symm (CohomologyClass.mk z) = b.symm v :=
    (congrArg a.symm hz).trans (a.symm_apply_apply (b.symm v))
  have hv' : b (a.symm (CohomologyClass.mk z)) = v :=
    (congrArg b hv).trans (b.apply_symm_apply v)
  exact congrArg (HomologicalComplex.homologyMap
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
      (ComplexShape.up ℤ)).map t) ((2 : ℕ) : ℤ))
    hv'

end HodgeAtoms
