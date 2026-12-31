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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cancel_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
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

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The marked evaluation map at the total site agrees with the actual
descended differential followed by the composite presentation comparison. -/
theorem bigJFixed_total_comparison
    {X : StackInGroupoids.{0}} {Y S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford (schemeStack Y))
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor)
    (h : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation g)
    (L : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : P.base = schemeStackSmoothAtlas Y)
    (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let Q := t.chartComparison
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let p := presentationCechMap hX hY.isAlgebraicStack P
    let ε := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) A.source hY
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
    let η := inducedEtaleRingedToposMorphism g hY hX
    let F := Ringed (presentationCechMap hY hS A)
    let δ := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (F.comp (Ringed p)))
    let M := dmCotangentToCechComposite hX hY.isAlgebraicStack hS P L Q
    IsIso M → ∃ (a : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε')),
      ringedToposCotangentDescendedMap ε ε' η (Ringed p) (RingedToposMorphism.id _)
        F (F.comp (Ringed p)) a δ =
        (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val ≫ M := by
  intro Q A p ε ε' η F δ M hM
  obtain ⟨⟨b,s,k,bc,be⟩,_,⟨_,j,_,v,_,_⟩,hs,hb,hk,_,_,_,hj,_⟩ :=
    bigJFixed_composite_presentation hX hY hS g h P L hL hP Q e
  dsimp only at hs hb hk hj
  subst b s
  have hk' := eq_of_heq hk
  have hj' := eq_of_heq hj
  subst k j
  let B : RelativeDmCotangentPresentation (g.vcomp h) :=
    ⟨L.base,P.source,P.chartMap ≫ Q.baseMap,bc,be⟩
  let idc := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h) ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm
  let I : RelativeDmCotangentPresentationMap A B g (𝟙 _) e :=
    ⟨P.chartMap, 𝟙 _, P.chartComm, v, (Category.comp_id _).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  let J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc :=
    ⟨Q.sourceMap, 𝟙 _, Q.sourceComm, v, Q.chartsComm.trans (Category.comp_id _).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  have ref := relativeDmCotangentDescent_refinement g (𝟙 _) e A L hY hX hS hS B I J
  have isoJ : IsIso (J.cotangentMap hX hX hS hS) := by
    have hh := (relativeDmCotangent_pasting hX hX hX hS hS hS (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      idc idc L B B).2.2 J
    rw [← hh]
    exact relativeDmCotangentIdentityDescent_isIso hX hS (g.vcomp h) L B
  let i := I.totalSquares hY hX hS hS
  let j := J.totalSquares hX hX hS hS
  let z := Q.totalSquares hX hX hS hY.isAlgebraicStack
  have eqj := bigJFixed_chart_cells _ _ _ _ _ _
    z.1.choose_spec.choose i.1.choose_spec.choose j.1.choose_spec.choose
    z.1.choose i.1.choose j.1.choose z.1.choose_spec.choose_spec
    i.1.choose_spec.choose_spec j.1.choose_spec.choose_spec
  let a := i.2.choose_spec.choose_spec.choose
  refine ⟨a, ?_⟩
  let r := (dmDerivedPullbackIdentityIso X hX).inv.app (L.cotangentObject hX hS)
  let D := (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val
  have cancel := bigJFixed_cancel_descended _ _ _ _ _ _ _ a _ _ _ _
    z.2.choose_spec.choose_spec.choose z.1.choose_spec.choose
    i.1.choose_spec.choose j.1.choose_spec.choose eqj r D
  have ca := cancel hM
  have cb := ca isoJ
  have cc := cb ref
  exact cc

end HodgeAtoms
