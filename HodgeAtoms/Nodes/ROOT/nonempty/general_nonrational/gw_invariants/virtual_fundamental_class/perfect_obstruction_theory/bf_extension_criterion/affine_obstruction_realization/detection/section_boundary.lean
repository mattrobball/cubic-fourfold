module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.retract_direct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.thickening_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.geometric_exact

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] Child1

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))

/-- Along a section, evaluation carries a factored derivation to a factored
connecting class, with a universal coefficient map on the first term. -/
theorem affineObstruction_section_boundary
    {U T : Scheme.{u}} (i : U ⟶ T) (hi : IsSquareZeroThickening i)
    (a : T ⟶ U) (ha : i ≫ a = 𝟙 U)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    {M : ShortComplex (SheafOfModules.{u+1} (EtaleRing U))} (hM : M.ShortExact)
    {L : DerivedCategory (SheafOfModules.{u+1} (EtaleRing U))}
    {X Y : DerivedCategory (SheafOfModules.{u+1} (EtaleRing T))}
    (d : L ⟶ (DerivedCategory.singleFunctor _ 0).obj M.X₃) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM U) (SchemeDM T)
    let P : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing U)) ⥤ DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)) := Sheaf.ringedToposTotalLeftPullback _ _ φ
    let ψ := inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T) (SchemeDM U)
    let G := Sheaf.moduleDirectImage ψ
    let su := (DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing U))).shiftIso 1 (-1) 0 (by decide)
    let st := (DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing T))).shiftIso 1 (-1) 0 (by decide)
    ∀ (z : P.obj L ⟶ X) (u : X ⟶ Y),
      (∀ v : (Sheaf.modulePullback _ _ φ).obj M.X₃ ⟶ G.obj M.X₃,
        ∃ ω : Y ⟶ (DerivedCategory.singleFunctor _ 0).obj (G.obj M.X₃),
          P.map d ≫ ringedToposSinglePullbackComparison φ 0 M.X₃ ≫
            (DerivedCategory.singleFunctor _ 0).map v = (z ≫ u) ≫ ω) →
      ∃ (v : (Sheaf.modulePullback _ _ φ).obj M.X₁ ⟶ G.obj M.X₁)
        (η : Y ⟶ ((DerivedCategory.singleFunctor _ 0).obj (G.obj M.X₁))⟦(1 : ℤ)⟧),
        (∀ Z : SheafOfModules.{u+1} (EtaleRing U), Function.Bijective
          (fun g : Z ⟶ M.X₁ => (Sheaf.modulePullback _ _ φ).map g ≫ v)) ∧
        P.map ((d ≫ hM.singleδ) ≫ su.hom.app M.X₁) ≫ ringedToposSinglePullbackComparison φ (-1) M.X₁ ≫
          (DerivedCategory.singleFunctor _ (-1)).map v = z ≫ (u ≫ η) ≫ st.hom.app (G.obj M.X₁) := by
  intro φ P ψ G su st z u h
  have heq : ψ.geometric.R.IsEquivalence := affineObstruction_thickening_equivalence i hi
  have hN := affineObstruction_geometric_exact ψ M hM
  obtain ⟨ec⟩ := affineObstruction_retract_direct i a ha
  obtain ⟨v, hv⟩ := affineObstruction_section_evaluation
    (Sheaf.modulePullbackDirectImageAdjunction _ _ φ) ec
  obtain ⟨ω, hd⟩ := h (v.app M.X₃)
  exact ⟨v.app M.X₁, ω ≫ hN.singleδ, hv M.X₁,
    affineObstruction_ringed_boundary φ G v hM hN d z u ω hd⟩

end HodgeAtoms.Stack
