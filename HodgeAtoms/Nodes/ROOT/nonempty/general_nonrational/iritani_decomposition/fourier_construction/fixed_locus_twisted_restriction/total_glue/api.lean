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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_cancel.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_refinement.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.raw_equalities
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent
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
/-- On the prescribed common chart, the comparison of a map with
the base-change differential implies its comparison with the first Čech arrow. -/
theorem bigJFixed_total_glue {W C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {g : St W ⟶ St C} {h : St C ⟶ St D}
    (G : RelativeDmCotangentPresentation g) (L : RelativeDmCotangentPresentation (g ≫ h))
    (Q : RelativeDmCotangentPresentationMap L G (𝟙 (St W)) h (λ_ (g ≫ h)))
    {V : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.toSchPseudofunctor)))}
    (α : V ⟶ L.cotangentObject hW hD) (hv : _)
    (bc : ofPresheafHom (yoneda.map (G.chartMap ≫ Q.baseMap)) ≫ L.base.map ≅
      G.source.map ≫ (g ≫ h)) (be : _)
    (iu : ofPresheafHom (yoneda.map (𝟙 L.base.U)) ≫ L.base.map ≅ L.base.map ≫ 𝟙 _) :
    let A := RelativeDmCotangentPresentation.mk (f := h) L.base G.base Q.baseMap Q.baseComm hv
    let B := RelativeDmCotangentPresentation.mk (f := g ≫ h) L.base G.source
      (G.chartMap ≫ Q.baseMap) bc be
    let idc := (λ_ (g ≫ h)) ≪≫ (ρ_ (g ≫ h)).symm
    ∀ (ic : _) (ih : _) (jc : _) (jh : _),
    let I : RelativeDmCotangentPresentationMap A B g (𝟙 _)
        (Iso.refl (g ≫ h) ≪≫ (ρ_ (g ≫ h)).symm) :=
      ⟨G.chartMap,𝟙 _,G.chartComm,iu,ic,ih⟩
    let J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc :=
      ⟨Q.sourceMap,𝟙 _,Q.sourceComm,iu,jc,jh⟩
    let M := dmCotangentToCechComposite hW hC hD G L Q
    let t := smoothAtlasCechMap h hC hD L.base G.base Q.baseMap Q.baseComm
    let p := presentationCechMap hW hC G
    let r := (dmDerivedPullbackIdentityIso W hW).inv.app (L.cotangentObject hW hD)
    let ε := relativeCotangentAugmentation hW.isAlgebraicStack (𝟙 (St W))
      (stackIdentity_isRepresentable W) G.source hW
    let i := I.totalCechRingedSquare hC hW.isAlgebraicStack hD hD
    ∀ a : V ⟶ (cechDerivedPullbackToDm hW hC G).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap)),
    IsIso M →
    a ≫ (unboundedTotalDirectImage ε).map
      (ringedToposCotangentBaseChange.{1} (Ringed t) _ _ (Ringed p) i.choose_spec.choose) =
        α ≫ r ≫ J.cotangentMap hW hW hD hD →
    a ≫ descendFromCechPullback hW hC G (cechCompositeCotangentMap t p) = α ≫ M := by
  intro A B idc ic ih jc jh I J M t p r ε i a hM ha
  have isoJ : IsIso (J.cotangentMap hW hW hD hD) := by
    have hh := (relativeDmCotangent_pasting hW hW hW hD hD hD (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      idc idc L B B).2.2 J
    rw [← hh]
    exact relativeDmCotangentIdentityDescent_isIso hW hD (g.vcomp h) L B
  rw [J.cotangentMap_def hW hW hD hD] at isoJ ha
  let j := J.totalSquares hW hW hD hD
  let z := Q.totalSquares hW hW hD hC
  have eqj := bigJFixed_chart_cells _ _ _ _ _ _
    z.1.choose_spec.choose i.choose_spec.choose j.1.choose_spec.choose
    z.1.choose i.choose j.1.choose z.1.choose_spec.choose_spec
    i.choose_spec.choose_spec j.1.choose_spec.choose_spec
  have funapp := bigJFixed_total_cancel hW hC hD G L Q α _ _
    i.choose_spec.choose j.1.choose_spec.choose eqj a
  have ca := funapp hM
  dsimp only [I,J,i,j,A,B,idc,ε,t,p,r] at ca isoJ ha
  have cb := ca isoJ
  exact cb ha.symm

end HodgeAtoms
