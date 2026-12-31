module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.cell_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.simplicial_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_first.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "Cmp" d:arg p:arg =>
  @CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type 1) _
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1

/-- Let two adjacent squares of semisimplicial algebraic spaces and a square with the same composite top map be
given, each with the canonical comparison of direct images. Then the outer square has a comparison that is pasted
from the first two, and its cotangent base-change map factors through that of the third square, followed by the
cotangent map of the composite. -/
@[blueprint "HodgeAtoms.Stack.exists_cotangentBaseChange_unit"]
theorem exists_cotangentBaseChange_unit {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (f : A ⟶ S) (q : T ⟶ S) (g : B ⟶ T) (a : B ⟶ A) (b : D ⟶ B) (m : D ⟶ A)
    (q' : U ⟶ T) (g' : D ⟶ U) (c : U ⟶ A)
    (hm : m = b ≫ a) (hm' : m = g' ≫ c)
    (w₁ : a ≫ f = g ≫ q) (w₂ : b ≫ g = g' ≫ q') (w₀ : c ≫ f = q' ≫ q)
    (d₁ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed a)) ((Ringed q).comp (Ringed g)))
    (d₂ : RingedToposMorphism.Iso ((Ringed g).comp (Ringed b)) ((Ringed q').comp (Ringed g')))
    (δ₀ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed c)) ((Ringed q).comp (Ringed q')))
    (h₁ : d₁.toGeometricIso.beta = Cmp f a ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₁) ≪≫ (Cmp q g).symm)
    (h₂ : d₂.toGeometricIso.beta = Cmp g b ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₂) ≪≫ (Cmp q' g').symm)
    (h₀ : δ₀.toGeometricIso.beta = Cmp f c ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₀) ≪≫ (Cmp q q').symm) :
    ∃ (δ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed m))
        ((Ringed q).comp ((Ringed q').comp (Ringed g'))))
      (σP : RingedToposMorphism.Iso (Ringed m) ((Ringed a).comp (Ringed b)))
      (κ : (ringedToposTotalLeftPullback _ _ (Ringed m)).obj (ringedToposCotangentComplex.{1} (Ringed f)) ≅
        (ringedToposTotalLeftPullback _ _ (Ringed g')).obj
          ((ringedToposTotalLeftPullback _ _ (Ringed c)).obj (ringedToposCotangentComplex.{1} (Ringed f)))),
      RingedToposChartCellPastes δ d₁
        (d₂.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) σP
        (ringedToposIsoSymm (RingedToposMorphism.rightUnitor _)) ∧
      ringedToposCotangentBaseChange.{1} (Ringed f) ((Ringed q').comp (Ringed g')) (Ringed q) (Ringed m) δ =
        κ.hom ≫ (ringedToposTotalLeftPullback _ _ (Ringed g')).map
            (ringedToposCotangentBaseChange.{1} (Ringed f) (Ringed q') (Ringed q) (Ringed c) δ₀) ≫
          cechCompositeCotangentMap q' g' := by
  obtain ⟨σP, hσP⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso a b m hm
  obtain ⟨σP', hσP'⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso c g' m hm'
  obtain ⟨δ, k₁, k₂⟩ := SimplicialSpaceEtaleSite.exists_chartCellPastes_unit f q g a b m q' g' c hm hm'
    w₁ w₂ w₀ d₁ d₂ δ₀ σP σP' h₁ h₂ h₀ hσP hσP'
  refine ⟨δ, σP, (ringedToposPastedPullbackComp (Ringed c) (Ringed g') (Ringed m) σP').symm.app
    (ringedToposCotangentComplex.{1} (Ringed f)), k₁, ?_⟩
  refine (ringedToposCotangentBaseChange_of_ring_paste
    (ringedToposChartCellPastes_baseRingMap k₂)).trans ?_
  exact congrArg (fun z => (ringedToposPastedPullbackComp (Ringed c) (Ringed g')
    (Ringed m) σP').inv.app (ringedToposCotangentComplex.{1} (Ringed f)) ≫
    (ringedToposTotalLeftPullback _ _ (Ringed g')).map
      (ringedToposCotangentBaseChange.{1} (Ringed f) (Ringed q') (Ringed q) (Ringed c) δ₀) ≫ z)
    (bigJFixed_cech_first q' g').symm

end HodgeAtoms.Stack
