module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {F X F' X' : StackInGroupoids.{u}}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
  {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
  {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
  {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)
local notation "Chart'" => RelativeDifferentialChart (f := i') (hX := hF') (hY := hX')

set_option backward.isDefEq.respectTransparency false

/-- The pointwise condition on the chart square identifies the two composite section pairs. -/
theorem chartCompatible_sectionPairs
    (cell : Cell(F', X; Pseudofunctor.StrongTrans.vcomp g i,
      Pseudofunctor.StrongTrans.vcomp i' f))
    (c : Chart) (c' : Chart')
    (m : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op c'.target.object))
    (q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object))
    (hq : IsDmChartMorphismCompatible cell c c' m q) :
    let σ := etaleCompositeSectionPair i g hX hF hF' c.target.object c.source.object
      c'.source.object c.square q
    (⟨σ.1, σ.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) c'.source.object.v cell⟩ :
      (sectionPairPresheaf (i'.vcomp f) c.target.object hX hF').obj (op c'.source.object)) =
      etaleCompositeSectionPair f i' hX hX' hF' c.target.object c'.target.object
        c'.source.object m c'.square := by
  intro σ
  refine sectionPair_ext_of_points (i'.vcomp f) hX hF' c.target.object c'.source.object _ _ ?_
  intro T x
  let hφ := Exists.choose hq
  let d := eqToHom (C := (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj T) (congrArg (fun k : c'.source.object.V ⟶ c.target.object.V =>
    (ULift.up (Discrete.mk (k.hom.app T.as x.down.as)) :
      (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj T)) hφ)
  refine ⟨d, ?_⟩
  have hs := etaleCompositeSectionPair_snd_app i g hX hF hF'
    c.target.object c.source.object c'.source.object c.square q T x
  have ht := etaleCompositeSectionPair_snd_app f i' hX hX' hF'
    c.target.object c'.target.object c'.source.object m c'.square T x
  have he := Exists.choose_spec hq T.as x.down.as
  let γ₀ := (cell.hom.as.app T).toNatTrans.app ((c'.source.object.v.app T).toFunctor.obj x)
  exact (congrArg (· ≫ γ₀) hs).trans ((Category.assoc _ _ _).trans
    (he.trans (congrArg ((c.target.object.v.app T).toFunctor.map d ≫ ·) ht.symm)))

/-- Base change on functions of a compatible pair of charts is ordinary pullback. -/
theorem dmConormalBaseChange_chart_function
    (cell : Cell(F', X; Pseudofunctor.StrongTrans.vcomp g i,
      Pseudofunctor.StrongTrans.vcomp i' f))
    (c : Chart) (c' : Chart')
    (m : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op c'.target.object))
    (q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object))
    (hq : IsDmChartMorphismCompatible cell c c' m q) (z : Γ(c.target.U, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hF hF').geometric
      (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' cell)
      (dmSectionPairPoint g hF hF' q)
      (dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
        (dmChartFunction c.target z)) =
    dmConormalPulledBackFunction i' hX' hF' (dmSectionPairPoint i' hX' hF' c'.square)
      (dmChartFunction c'.target ((relativeChartMap f hX' hX c'.target c.target m).appTop z)) := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rf := inducedEtaleRingedToposMorphism f hX hX'
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let E := etaleRingedToposSquareIso hF hX hF' hX' i f g i' cell
  have hs : cotangentPulledBackRingSections rf.geometric rf.structureMap
      (dmSectionPairPoint f hX hX' m) (dmChartFunction c.target z) =
        dmChartFunction c'.target ((relativeChartMap f hX' hX c'.target c.target m).appTop z) := by
    refine ((ringedInverseImage_sections_locally_pulledBack rf.geometric
      (structureSheafCommRing X.toSchPseudofunctor)).2 rf.structureMap _ _).trans ?_
    exact dmStructureMap_chartFunction f hX hX' c'.target c.target m z
  rw [dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def,
    dmConormalBaseChangeRingMap_eq_squareBaseRingMap, ← hs]
  refine squareBaseRingMap_pulledBackRingSections ri ri' rf rg E
    (dmSectionPairPoint i hX hF c.square) (dmSectionPairPoint g hF hF' q)
    (dmSectionPairPoint f hX hX' m) (dmSectionPairPoint i' hX' hF' c'.square) ?_ _
  have h := etaleSquareIso_alpha_sectionPairs hF hX hF' hX' i f g i' cell
    c.target.object c.source.object c'.target.object c'.source.object c.square q m c'.square
    (chartCompatible_sectionPairs cell c c' m q hq)
  rw [← Category.assoc, sheafifiedYonedaMap_comp, sheafifiedYonedaMap_comp,
    sheafifiedYonedaMap_comp]
  simp only [dmSectionPairPoint_eq_sectionPairs]
  exact congrArg (fun z => ((sheafificationAdjunction (etaleTopology F'.toSchPseudofunctor)
    (Type (u + 1))).homEquiv (yoneda.obj c'.source.object) _).symm (yonedaEquiv.symm z)) h

end HodgeAtoms
