module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.simplicialDegreeCell_value

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open SimplicialSpaceEtaleSite CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Pseudofunctor.StrongTrans
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A ringed morphism realizes restriction in degree j if its inverse image
is restriction on sets, its structure map is invertible, and the comparison
respects the canonical map on functions. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.0.HodgeAtoms.Stack.IsRingedDegreeRestriction"]
def IsRingedDegreeRestriction (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (j : SemiSimplexCategoryᵒᵖ)
    (p : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf D)
      (structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor)) : Prop :=
    IsIso p.structureMap ∧
    let J := topology D
    let K := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let B := SimplicialSpaceEtaleSite.structureSheaf D
    let Bn := structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let F := degreeInclusion D j
    letI : F.IsContinuous K J :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D j H)⟩
    let β : Bn ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj B :=
      ⟨(simplicialDegreeStructureSheafIso (X := D) j).hom⟩
    ∃ θ : p.geometric.L ≅ F.sheafPushforwardContinuous (Type (u + 1)) K J,
      θ.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj B) =
        (sheafCompose K (forget CommRingCat.{u + 1})).map (p.structureMap ≫ β)

/-- Construct a realization of degree restriction from its defining conditions. -/
theorem IsRingedDegreeRestriction.ofConditions
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (j : SemiSimplexCategoryᵒᵖ)
    (p : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf D)
      (structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor))
    (h : IsIso p.structureMap ∧
    let J := topology D
    let K := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let B := SimplicialSpaceEtaleSite.structureSheaf D
    let Bn := structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let F := degreeInclusion D j
    letI : F.IsContinuous K J :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D j H)⟩
    let β : Bn ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj B :=
      ⟨(simplicialDegreeStructureSheafIso (X := D) j).hom⟩
    ∃ θ : p.geometric.L ≅ F.sheafPushforwardContinuous (Type (u + 1)) K J,
      θ.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj B) =
        (sheafCompose K (forget CommRingCat.{u + 1})).map (p.structureMap ≫ β)) : IsRingedDegreeRestriction D j p := h

/-- A degree restriction has an invertible structure map. -/
theorem IsRingedDegreeRestriction.structureMap_isIso
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {j : SemiSimplexCategoryᵒᵖ}
    {p : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf D)
      (structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor)}
    (h : IsRingedDegreeRestriction D j p) : IsIso p.structureMap := h.1

set_option backward.isDefEq.respectTransparency false in
/-- The square of a diagram map with the two degree restrictions commutes
as a square of ringed topoi, using the canonical comparisons on functions. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.0.HodgeAtoms.Stack.simplicialDegreeProjectionCell"]
theorem simplicialDegreeProjectionCell
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (j : SemiSimplexCategoryᵒᵖ) :
    let B := SimplicialSpaceEtaleSite.structureSheaf D
    let A := SimplicialSpaceEtaleSite.structureSheaf E
    let Bj := structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let Aj := structureSheafCommRing (ofAlgSpace (E.obj j)).toSchPseudofunctor
    let t := SimplicialSpaceEtaleSite.ringedToposMorphism b (pullbackFunctor_isSiteMorphism b)
    let l := inducedEtaleRingedToposMorphism (ofPresheafHom (b.app j).hom)
      (algebraicSpace_isDeligneMumford (E.obj j)) (algebraicSpace_isDeligneMumford (D.obj j))
    ∀ (p : RingedToposMorphism B Bj) (q : RingedToposMorphism A Aj),
      IsRingedDegreeRestriction D j p → IsRingedDegreeRestriction E j q →
      Nonempty (RingedToposMorphism.Iso (t.comp p) (q.comp l)) := by
  intro B A Bj Aj t l p q hp hq
  have : (degreeInclusion D j).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor) (topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D j H)⟩
  have : (degreeInclusion E j).IsContinuous
      (etaleTopology (ofAlgSpace (E.obj j)).toSchPseudofunctor) (topology E) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf E j H)⟩
  obtain ⟨θD, hθD⟩ := hp.2
  obtain ⟨θE, hθE⟩ := hq.2
  obtain ⟨δ, -⟩ := exists_simplicialDegreeCell_value b j p q θD θE hθD hθE
  exact ⟨δ⟩

end HodgeAtoms.Stack
