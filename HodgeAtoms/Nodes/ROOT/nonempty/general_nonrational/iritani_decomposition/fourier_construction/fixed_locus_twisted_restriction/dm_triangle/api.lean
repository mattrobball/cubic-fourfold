module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_descent.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.cechDerivedPullbackToDm
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cancel_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_triangle
public import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.pullback_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Use the exact chart map and cell of a transitivity lift as the target
cotangent presentation when the source atlas is étale and the base atlas is the identity. -/
theorem bigJFixed_dm_target_presentation
    {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom (Y) (schemeStack S))
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (aY : SmoothAtlas Y.toSchPseudofunctor)
    (haS : aS = schemeStackSmoothAtlas S) (haY : IsRepresentableWith (HoldsViaSome @Etale) aY.map)
    (k : aY.U ⟶ aS.U)
    (comm : ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aY.map ≫ h) :
    ∃ (r : (schemeStack aY.U).toSchPseudofunctor ⟶
        (twoFibreProductStack h aS.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst h aS.map ≅ aY.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd h aS.map ≅
        ofPresheafHom (yoneda.map k)),
      Bicategory.whiskerRightIso ex h ≪≫ comm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst h aS.map) h ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm h aS.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd h aS.map) aS.map).symm ≪≫
              Bicategory.whiskerRightIso es aS.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
    have hg : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (aS.map.app c).toFunctor.IsEquivalence := by
      subst aS
      rintro ⟨⟨T⟩⟩
      exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
        (schemeStackSmoothAtlas_map_isFiberwiseEquiv S) T
    have hv := haY
    refine ⟨twoFibreProductLift h _ aY.map _ comm.symm,
      twoFibreProductLift_fstIso h _ aY.map _ comm.symm,
      twoFibreProductLift_sndIso h _ aY.map _ comm.symm, ?_, ?_, ?_⟩
    · apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack (C := aY.U) (T := S) _ _).elim _ _
    · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aY.map
        (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr hv
    · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aY.map
        (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr aY.isSurjective

end HodgeAtoms
end

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option cleanup.letToHave false in
/-- Realize the descended evaluation differential on the very same source
chart as the evaluation map and with identity base changes. -/
theorem bigJFixed_dm_composite_presentation
    {X : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : St X ⟶ St (Y)) (h : St (Y) ⟶ St (schemeStack S))
    (P : RelativeDmCotangentPresentation g)
    (L : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : IsRepresentableWith (HoldsViaSome @Etale) P.base.map)
    (Q : RelativeDmCotangentPresentationMap L P (𝟙 (St X)) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)))
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_dm_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let idc := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm
    ∃ (B : RelativeDmCotangentPresentation (g.vcomp h))
      (I : RelativeDmCotangentPresentationMap A B g (𝟙 _) e)
      (J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc),
      B.source = P.source ∧ B.base = L.base ∧ HEq B.chartMap (P.chartMap ≫ Q.baseMap) ∧
      HEq I.sourceMap P.chartMap ∧ HEq J.sourceMap Q.sourceMap ∧
      HEq I.baseMap (𝟙 L.base.U) ∧ HEq J.baseMap (𝟙 L.base.U) ∧
      (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app (L.cotangentObject hX hS) ≫
          J.cotangentMap hX hX hS hS = I.cotangentMap hY hX hS hS := by
  intro A idc
  have heq (T : Scheme.{0}) (a : SmoothAtlas (St (schemeStack T)))
      (ha : a = schemeStackSmoothAtlas T) :
      ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (a.map.app c).toFunctor.IsEquivalence := by
    subst a
    rintro ⟨⟨W⟩⟩
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (schemeStackSmoothAtlas_map_isFiberwiseEquiv T) W
  have hv : IsRepresentableWith (HoldsViaSome @Etale) P.source.map := by
    obtain ⟨r, ex, _, _, hr, _⟩ := P.etaleCover
    have hf := twoFibreProductFst_isRepresentableWith g P.base.map hP
    exact isRepresentableWith_of_iso ex (IsRepresentableWith.etale_comp r _ hr hf)
  let k := P.chartMap ≫ Q.baseMap
  let d : ofPresheafHom (yoneda.map k) ≅
      ofPresheafHom (yoneda.map P.chartMap) ≫ ofPresheafHom (yoneda.map Q.baseMap) := by
    dsimp only [k]
    rw [Functor.map_comp]
    exact Pseudofunctor.ofPresheafMapComp _ _
  let c : ofPresheafHom (yoneda.map k) ≫ L.base.map ≅ P.source.map ≫ g.vcomp h :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d L.base.map ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ Q.baseComm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) P.chartComm h ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _
  let B : RelativeDmCotangentPresentation (g.vcomp h) :=
    ⟨L.base, P.source, k, c, by
      refine ⟨twoFibreProductLift _ _ _ _ c.symm, twoFibreProductLift_fstIso _ _ _ _ c.symm,
        twoFibreProductLift_sndIso _ _ _ _ c.symm, ?_, ?_, ?_⟩
      · apply Iso.ext
        exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _
      · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence _ _ _ _
          (heq S L.base hL) c.symm).mpr hv
      · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence _ _ _ _
          (heq S L.base hL) c.symm).mpr P.source.isSurjective⟩
  let u : ofPresheafHom (yoneda.map (𝟙 L.base.U)) ≅ 𝟙 (St (schemeStack L.base.U)) := by
    rw [yoneda.map_id]
    exact Pseudofunctor.ofPresheafMapId _
  let v := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u L.base.map ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) L.base.map ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) L.base.map).symm
  let I : RelativeDmCotangentPresentationMap A B g (𝟙 _) e :=
    ⟨P.chartMap, 𝟙 _, P.chartComm, v, (Category.comp_id k).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  let J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc :=
    ⟨Q.sourceMap, 𝟙 _, Q.sourceComm, v, Q.chartsComm.trans (Category.comp_id k).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  exact ⟨B,I,J,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,
    relativeDmCotangentDescent_refinement g (𝟙 _) e A L hY hX hS hS B I J⟩

end HodgeAtoms
end

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option cleanup.letToHave false in
/-- The marked evaluation map at the total site agrees with the actual
descended differential followed by the composite presentation comparison. -/
theorem bigJFixed_dm_total_comparison
    {X : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (h : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation g)
    (L : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : IsRepresentableWith (HoldsViaSome @Etale) P.base.map)
    (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let Q := t.chartComparison
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_dm_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let p := presentationCechMap hX hY.isAlgebraicStack P
    let ε := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) A.source hY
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
    bigJFixed_dm_composite_presentation hX hY hS g h P L hL hP Q e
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
  have ir : IsIso r := by unfold r; infer_instance
  have cancel := @bigJFixed_cancel_descended _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _
    z.2.choose_spec.choose_spec.choose z.1.choose_spec.choose
    i.1.choose_spec.choose j.1.choose_spec.choose eqj _ r ir D
  have ca := cancel hM
  have cb := ca isoJ
  have cc := cb ref
  exact cc

end HodgeAtoms
end

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option cleanup.letToHave false in
/-- The descended evaluation square gives transitivity with the actual
cotangent differential, over any chosen absolute presentation. -/
theorem bigJFixed_dm_descended_triangle
    {X : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (h : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation g)
    (L H : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : IsRepresentableWith (HoldsViaSome @Etale) P.base.map)
    (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let Q := t.chartComparison
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_dm_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let p := presentationCechMap hX hY.isAlgebraicStack P
    let ε := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) A.source hY
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
    let η := inducedEtaleRingedToposMorphism g hY hX
    let F := Ringed (presentationCechMap hY hS A)
    let δ := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (F.comp (Ringed p)))
    let M := dmCotangentToCechComposite hX hY.isAlgebraicStack hS P L Q
    let R := smoothPullbackToCotangentPullback hX hY.isAlgebraicStack hS P L Q t.atlasLift
    ∀ (_ : IsIso R) (_ : IsIso M) (a : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε')),
      ringedToposCotangentDescendedMap ε ε' η (Ringed p) (RingedToposMorphism.id _)
        F (F.comp (Ringed p)) a δ =
        (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val ≫ M →
      ∃ r, Triangle.mk
        (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A H).val
        ((dmCotangentIdentitySquareIso hX hS (g.vcomp h) L H).inv ≫
          relativeDmCotangentChangeBaseMap h _ Q hX hY.isAlgebraicStack hS) r ∈ distTriang _ := by
  intro Q A p ε ε' η F δ M R hR hM a ha
  obtain ⟨i, hi⟩ := smoothRelativeCotangentPullbackIso hX hY hS P A p a
  let D := (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val
  have get := bigJFixed_first_descent hX hY.isAlgebraicStack hS P L t D hR hM
  dsimp only [cechDerivedPullbackToDm, Functor.comp_obj, smoothAtlasCechMap] at get
  have sq := hi.trans ha
  dsimp only [p, ringedToposCotangentComplex, presentationCechMap, A, Q] at i
  have marked : ∃ j : (dmStackDerivedPullback g hY hX).obj (A.cotangentObject hY hS) ≅
      t.pullback, j.hom ≫ t.first = D := by
    have step := get i (by
      refine Eq.trans ?_ sq
      rw [bigJFixed_cech_first]
      dsimp only [descendFromCechPullback, p, ε', η, F, δ, M, D, ringedToposCotangentComplex,
        presentationCechMap, A, Q, smoothAtlasCechMap]
      )
    exact ⟨step.choose, step.choose_spec.1⟩
  obtain ⟨j,hj⟩ := marked
  have tri := bigJFixed_evaluation_triangle hX hY hS g h P L H t A e (𝟙 _) j
    (hj.trans (Category.id_comp D).symm)
  rw [Category.id_comp] at tri
  exact ⟨_,tri⟩

end HodgeAtoms
end

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false in
/-- Descent for a composite through a Deligne–Mumford stack, with first arrow the actual
cotangent pullback along the specified square. -/
theorem bigJFixed_dm_triangle
    {X : StackInGroupoids.{0}} {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (h : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (a : SmoothAtlas Y.toSchPseudofunctor) (ha : IsRepresentableWith (HoldsViaSome @Etale) a.map)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX
      hY.isAlgebraicStack a
    ∃ (A : RelativeDmCotangentPresentation h) (L : RelativeDmCotangentPresentation (g.vcomp h))
      (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L), ∃ r,
      Triangle.mk (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val
        ((dmCotangentIdentitySquareIso hX hS (g.vcomp h) L L).inv ≫
          relativeDmCotangentChangeBaseMap h _ t.chartComparison hX hY.isAlgebraicStack hS) r ∈ distTriang _ := by
  obtain ⟨L,hL,⟨t⟩⟩ := bigJFixed_evaluation_transitivity hX hY.isAlgebraicStack hS g h
    a
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hY.isAlgebraicStack
    a
  have hP₀ := RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := g) hX
    hY.isAlgebraicStack a
  have hP : IsRepresentableWith (HoldsViaSome @Etale) P.base.map := by rw [show P.base = a from hP₀]; exact ha
  have hM := dmCotangentToCechComposite_isIso hX hY.isAlgebraicStack hS P L
    t.chartComparison t.atlasLift
  have hR := smoothPullbackToCotangentPullback_isIso hX hY.isAlgebraicStack hS P L
    t.chartComparison t.atlasLift
  have cmp := bigJFixed_dm_total_comparison hX hY hS g h P L hL hP t e hM
  obtain ⟨a, ha⟩ := cmp
  have des := bigJFixed_dm_descended_triangle hX hY hS g h P L L hL hP t e hR hM
  obtain ⟨r, hr⟩ := des a ha
  exact ⟨_, L, t, r, hr⟩

end HodgeAtoms
end

