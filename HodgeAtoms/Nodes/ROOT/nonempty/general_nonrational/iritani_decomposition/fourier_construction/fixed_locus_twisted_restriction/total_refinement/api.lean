module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_descent.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.cechDerivedPullbackToDm
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.composite_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cancel_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.raw_equalities
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
open DerivedCategory
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The relative pullback pair for the first projection on the pasted
chart has the source of the first Čech differential as its first component. -/
theorem bigJFixed_total_refinement {W C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {g : St W ⟶ St C} {h : St C ⟶ St D}
    (G : RelativeDmCotangentPresentation g) (b : SmoothAtlas (St D))
    (l : G.base.U ⟶ b.U) (v : ofPresheafHom (yoneda.map l) ≫ b.map ≅ G.base.map ≫ h)
    (hv : _) (bc : ofPresheafHom (yoneda.map (G.chartMap ≫ l)) ≫ b.map ≅ G.source.map ≫ (g ≫ h))
    (be : _) (iu : ofPresheafHom (yoneda.map (𝟙 b.U)) ≫ b.map ≅ b.map ≫ 𝟙 _) :
    let A := RelativeDmCotangentPresentation.mk (f := h) b G.base l v hv
    let B := RelativeDmCotangentPresentation.mk (f := g ≫ h) b G.source (G.chartMap ≫ l) bc be
    ∀ (ic : _) (ih : _),
    let I : RelativeDmCotangentPresentationMap A B g (𝟙 _)
        (Iso.refl (g ≫ h) ≪≫ (ρ_ (g ≫ h)).symm) :=
      ⟨G.chartMap,𝟙 _,G.chartComm,iu,ic,ih⟩
    let t := smoothAtlasCechMap h hC hD b G.base l v
    let p := presentationCechMap hW hC G
    let ε := relativeCotangentAugmentation hW.isAlgebraicStack (𝟙 (St W))
      (stackIdentity_isRepresentable W) G.source hW
    let i := I.totalCechRingedSquare hC hW.isAlgebraicStack hD hD
    I.cotangentPullbackToDm hC hW hD hD =
      ⟨(cechDerivedPullbackToDm hW hC G).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap)),
        (unboundedTotalDirectImage ε).map
          (ringedToposCotangentBaseChange.{1} (Ringed t) _ _ (Ringed p) i.choose_spec.choose)⟩ := by
  intro A B ic ih I t p ε i
  rw [I.cotangentPullbackToDm_eq_pair hC hW hD hD]
  dsimp only [cechDerivedPullbackToDm, CategoryTheory.Functor.comp_obj, I, A, B, t, p, ε, i,
    presentationCechMap, smoothAtlasCechMap, representedSmoothCech, cechSiteHasDerivedCategory,
    ringedToposCotangentComplex]

end HodgeAtoms
