module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_conormal_end_square_kernel

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A closed immersion admits a conormal truncation with the identity
identification of the conormal module, without changing its basis. -/
theorem bigJFixed_principal_end {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] (I : RelativeDmCotangentPresentation (schemeStackMap i)) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let D := DifferentialStackModules (schemeStack U)
    let τ := DerivedCategory.TStructure.t (C := D)
    let S := DerivedCategory.singleFunctor D 0
    let Q := comparisonIdeal i
    ∃ (closed : (τ.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
        (S.obj Q)⟦(1 : ℤ)⟧)
      (e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj
        (cotangentCochainComplexOfSheafMap.{1} g.structureMap)) ≅ (S.obj Q)⟦(1 : ℤ)⟧),
      isCotangentConormalTruncation.{1} g.structureMap e ∧
      closed.hom = (τ.truncGE (-1)).map (schemeCotangentPresentationIso i I).inv ≫
        e.hom ≫ (S.map (𝟙 Q))⟦(1 : ℤ)⟧' := by
  intro hP hU g D τ S Q
  have hs := HodgeAtoms.isLocallySurjective_structureMap_of_isClosedImmersion hP hU
    (schemeStackMap_isClosedImmersion i)
  obtain ⟨e, he⟩ := cotangentConormalTruncation_of_surj g.structureMap hs
  exact ⟨(τ.truncGE (-1)).mapIso (schemeCotangentPresentationIso i I).symm ≪≫
    e ≪≫ (shiftFunctor (DerivedCategory D) (1 : ℤ)).mapIso (S.mapIso (Iso.refl Q)), e, he, rfl⟩
end HodgeAtoms
