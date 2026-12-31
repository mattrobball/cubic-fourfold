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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_iso.api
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
/-- Cancel a base change on the total site against the canonical
transitivity comparison for an arbitrary chart of the tower. -/
theorem bigJFixed_total_cancel {W C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {g : St W ⟶ St C} {h : St C ⟶ St D}
    (G : RelativeDmCotangentPresentation g) (L : RelativeDmCotangentPresentation (g ≫ h))
    (Q : RelativeDmCotangentPresentationMap L G (𝟙 (St W)) h (λ_ (g ≫ h)))
    {V : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.toSchPseudofunctor)))}
    (α : V ⟶ L.cotangentObject hW hD) :
    let M := dmCotangentToCechComposite hW hC hD G L Q
    let t := smoothAtlasCechMap h hC hD L.base G.base Q.baseMap Q.baseComm
    let p := presentationCechMap hW hC G
    let z := Q.totalSquares hW hW hD hC
    let r := (dmDerivedPullbackIdentityIso W hW).inv.app (L.cotangentObject hW hD)
    let ε := relativeCotangentAugmentation hW.isAlgebraicStack (𝟙 (St W))
      (stackIdentity_isRepresentable W) G.source hW
    ∀ {E : Type 1} [SmallCategory E] {J : GrothendieckTopology E} {S : Sheaf J CommRingCat.{1}}
      (q : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech D hD L.base)) S)
      (F : RingedToposMorphism S (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech W hW.isAlgebraicStack G.source)))
      (u : RingedToposMorphism.Iso ((Ringed t).comp (Ringed p)) (q.comp F))
      (v : RingedToposMorphism.Iso _ (q.comp F))
      (_ : z.1.choose_spec.choose.trans u = v)
      (i : V ⟶ (cechDerivedPullbackToDm hW hC G).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap))),
    let N := ringedToposCotangentDescendedMap _ ε (inducedEtaleRingedToposMorphism _ hW hW)
      _ q _ F z.2.choose_spec.choose_spec.choose v
    IsIso M → IsIso N →
    α ≫ r ≫ N = i ≫ (unboundedTotalDirectImage ε).map
      (ringedToposCotangentBaseChange.{1} (Ringed t) F q (Ringed p) u) →
    i ≫ descendFromCechPullback hW hC G (cechCompositeCotangentMap t p) = α ≫ M := by
  intro M t p z r ε E cat J S q F u v hv i N hm hn ha
  have ht := bigJFixed_tower_iso hW hC hD G L Q
  dsimp only at ht
  unfold M at hm ⊢
  rw [ht] at hm ⊢
  rw [bigJFixed_cech_first]
  have hh := bigJFixed_cancel_base ε (Ringed p) q (Ringed t) F _ _ _ _
    z.2.choose_spec.choose_spec.choose z.1.choose_spec.choose u v hv r α i
  have ha₁ := hh hm
  exact ha₁ hn ha

end HodgeAtoms
