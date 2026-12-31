module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

theorem coneSpecialization_ringSquare (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W')
    (O₁ : AlgebraicSpaceEtaleObject (schemeStack W.U).toSchPseudofunctor)
    (O₂ : AlgebraicSpaceEtaleObject (schemeStack W'.U).toSchPseudofunctor) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let Z := Z₁
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  ∀ (v : (sectionPairPresheaf (schemeStackMap sq.h) O₁ hU hU₂).obj (op O₂)),
  let f₁ := ((sliceChartFunctor hX Z).obj O₁).hom
  let f₂ := ((sliceChartFunctor hX' Z₂).obj O₂).hom
  let pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op O₁) :=
    ⟨EtaleSiteHom.φ f₁, (EtaleSiteHom.iso f₁).symm⟩
  let pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op O₂) :=
    ⟨EtaleSiteHom.φ f₂, (EtaleSiteHom.iso f₂).symm⟩
  let ri := inducedEtaleRingedToposMorphism g hX hX'
  let rf := inducedEtaleRingedToposMorphism W.toSource hX hU
  let rg := inducedEtaleRingedToposMorphism W'.toSource hX' hU₂
  let ri' := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let E := etaleRingedToposSquareIso hX' hX hU₂ hU g W.toSource W'.toSource (schemeStackMap sq.h) sq.c₁
  ∀ z : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op Z),
    cotangentPulledBackRingSections rg.geometric
      (Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg E).1
      (dmSectionPairPoint W'.toSource hX' hU₂ pt₂)
      (dmConormalPulledBackFunction g hX hX' (dmSectionPairPoint g hX hX' u) z) =
    cotangentPulledBackRingSections ri'.geometric (𝟙 _)
      (dmSectionPairPoint (schemeStackMap sq.h) hU hU₂ v)
      (cotangentPulledBackRingSections rf.geometric rf.structureMap
        (dmSectionPairPoint W.toSource hX hU pt) z) := by
  intro Z₁ Z₂ u Z hU hU₂ v f₁ f₂ pt pt₂ ri rf rg ri' E z
  rw [dmConormalPulledBackFunction_def]
  refine squareBaseRingMap_pulledBackRingSections ri ri' rf rg E
    (dmSectionPairPoint g hX hX' u) (dmSectionPairPoint W'.toSource hX' hU₂ pt₂)
    (dmSectionPairPoint W.toSource hX hU pt) (dmSectionPairPoint (schemeStackMap sq.h) hU hU₂ v) ?_ z
  have h := etaleSquareIso_alpha_sectionPairs hX' hX hU₂ hU g W.toSource W'.toSource
    (schemeStackMap sq.h) sq.c₁ Z Z₂ O₁ O₂ u pt₂ pt v (coneSpecialization_pairSquare hX hX' sq O₁ O₂ v)
  erw [← Category.assoc, sheafifiedYonedaMap_comp, sheafifiedYonedaMap_comp, sheafifiedYonedaMap_comp]
  erw [dmSectionPairPoint_eq_sectionPairs, dmSectionPairPoint_eq_sectionPairs,
    dmSectionPairPoint_eq_sectionPairs, dmSectionPairPoint_eq_sectionPairs]
  exact congrArg (fun z => ((sheafificationAdjunction (etaleTopology (schemeStack W'.U).toSchPseudofunctor)
    (Type 1)).homEquiv (yoneda.obj O₂) _).symm (yonedaEquiv.symm z)) h
end HodgeAtoms.Stack
