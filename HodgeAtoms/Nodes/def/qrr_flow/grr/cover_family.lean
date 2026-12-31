module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_reflect
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.scheme_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map

/-! # The ambient curve of a scheme cover is a flat proper family of curves -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
  TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- The ambient curve of a cover is a flat proper family of curves. -/
theorem qrrFlowGRRCover_family {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) :
    ∃ _ : LocallyOfFiniteType c.ambientProj.left, Flat c.ambientProj.left ∧ IsProper c.ambientProj.left ∧
      Stacks.AlgebraicGeometry.RelativeDimension c.ambientProj.left 1 ∧
      PureRelativeDimension 1 c.ambientProj.left := by
  by_cases hs : δ ≠ 0 ∨ 3 ≤ n + 1
  · -- The stable case: base change of the universal curve along the ambient chart.
    have hfg : IsProperStack (fg(A, n + 1, δ, hs)).left ∧
        IsFlatMorphismDMStacks (fg(A, n + 1, δ, hs)).left ∧
        IsPureRelativeDimensionDMStacks (fg(A, n + 1, δ, hs)).left 1 :=
      Stack.actualStabilizationStableRange_morphism_properties A (n + 1) δ hs
    obtain ⟨sq, hapex, -, hsnd⟩ := c.ambientSquare hs
    have hsq := Stack.twoCartesianSquare_snd_flat_pure sq hfg.2.1 hfg.2.2
    obtain ⟨hF, hG, hH, apex, fst, snd, comm, hequiv⟩ := sq
    subst hapex
    have hsnd' : snd = schemeStackMap c.ambientProj.left := eq_of_heq hsnd
    have hflatDM : IsFlatMorphismDMStacks (schemeStackMap c.ambientProj.left) :=
      hsnd' ▸ hsq.1
    have hpureDM : IsPureRelativeDimensionDMStacks (schemeStackMap c.ambientProj.left) 1 :=
      hsnd' ▸ hsq.2
    have hπE : IsRepresentableWith (HoldsViaSome @Etale)
        (schemeStackMap (𝟙 c.ambientCurve.left)) := by
      rw [Stack.schemeStackMap_id_eq]
      exact (Stack.schemeStack_id_isRepresentableWith _).1
    have hπS : IsRepresentableWith (HoldsViaSome @Surjective)
        (schemeStackMap (𝟙 c.ambientCurve.left)) := by
      rw [Stack.schemeStackMap_id_eq]
      exact (Stack.schemeStack_id_isRepresentableWith _).2
    have hflat : Flat c.ambientProj.left :=
      Stack.flat_of_isFlatMorphismDMStacks _ hflatDM _ hπE hπS _
        (by rw [← Stack.schemeStackMap_comp_eq, CategoryTheory.Category.id_comp])
  -- Properness: base change of the forgetful map, then descent to schemes.
    have hclosed : ∀ (T : Scheme.{0})
        (t : StackInGroupoids.Hom (schemeStack T) (M(A, n + 1, δ)).X),
        @IsClosedMap _ _ (Stack.dmFiniteTypeProperStacks.pointsTopology _)
          (Stack.dmFiniteTypeProperStacks.pointsTopology _)
          (Stack.stackPointsMap (X := Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t)
            (Y := schemeStack T)
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t)) := by
      intro T t
      obtain ⟨R, hR⟩ := ((Stack.IsProperStack.iff_representable _).1 hfg.1).2.2 T t
      have hUC : Stack.IsUniversallyClosedHom R.toBase :=
        ((Stack.isProperHom_iff R.toBase).1 hR).2.2
      have hclosedPts : IsClosedMap (Points.map R.toBase) :=
        Stack.isClosedMap_of_isUniversallyClosedHom _ hUC
      have hcont : ∀ {X Y : StackInGroupoids.{0}} (φ : StackInGroupoids.Hom X Y),
          @Continuous _ _ (Stack.dmFiniteTypeProperStacks.pointsTopology X)
            (Stack.dmFiniteTypeProperStacks.pointsTopology Y) (Stack.stackPointsMap φ) := by
        intro X Y φ
        have hmap : Classical.choose (Stack.points_map_continuous φ) =
            Stack.stackPointsMap φ := by
          rw [Stack.pointsMaps_choose_eq]
          funext x
          induction x using Quot.ind with
          | _ q =>
            rw [Stack.stackPointsMap_mk]
            exact (Classical.choose_spec (Stack.stackPoints_map_continuous φ)).2 q
        rw [← hmap]
        exact (Classical.choose_spec (Stack.points_map_continuous φ)).1
      obtain ⟨e2, he2⟩ := Stack.points_space_agreement_homeomorph (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)
      let e2' : @Homeomorph (Points (yoneda.obj T))
          (Stack.dmFiniteTypeProperStacks.points (schemeStack T)) inferInstance
          (Stack.dmFiniteTypeProperStacks.pointsTopology (schemeStack T)) := e2
      obtain ⟨eR, heR⟩ := Stack.points_space_agreement_homeomorph ⟨R.space, R.isAlgebraicSpace⟩
      letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points (schemeStack T)) :=
        Stack.dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points
          (Stack.ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T))) :=
        Stack.dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points
          (Stack.ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩)) :=
        Stack.dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points
          (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t)) :=
        Stack.dmFiniteTypeProperStacks.pointsTopology _
      let E := R.bicategoricalEquivalence
      let hEhom : StackInGroupoids.Hom (Stack.ofAlgSpace
          ⟨R.space, R.isAlgebraicSpace⟩)
          (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t) := E.hom
      let hEinv : StackInGroupoids.Hom (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t)
          (Stack.ofAlgSpace
            ⟨R.space, R.isAlgebraicSpace⟩) := E.inv
      have hcomp1 : Stack.stackPointsMap hEinv ∘ Stack.stackPointsMap hEhom =
          (id : Stack.dmFiniteTypeProperStacks.points
            (Stack.ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩) →
            Stack.dmFiniteTypeProperStacks.points
            (Stack.ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩)) := by
        have h := Stack.stackPointsMap_comp_of_iso hEhom hEinv
          (Pseudofunctor.StrongTrans.id _) E.unit.symm
        rwa [Stack.stackPointsMap_id] at h
      have hcomp2 : Stack.stackPointsMap hEhom ∘ Stack.stackPointsMap hEinv =
          (id : Stack.dmFiniteTypeProperStacks.points
            (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t) →
            Stack.dmFiniteTypeProperStacks.points
            (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t)) := by
        have h := Stack.stackPointsMap_comp_of_iso hEinv hEhom
          (Pseudofunctor.StrongTrans.id _) E.counit
        rwa [Stack.stackPointsMap_id] at h
      let hequiv : @Homeomorph
          (Stack.dmFiniteTypeProperStacks.points
            (Stack.ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩))
          (Stack.dmFiniteTypeProperStacks.points
            (Stack.twoFibreProductStack (fg(A, n + 1, δ, hs)).left t))
          (Stack.dmFiniteTypeProperStacks.pointsTopology _)
          (Stack.dmFiniteTypeProperStacks.pointsTopology _) :=
        ⟨⟨Stack.stackPointsMap hEhom, Stack.stackPointsMap hEinv,
          fun y => congrFun hcomp1 y, fun y => congrFun hcomp2 y⟩, hcont _, hcont _⟩
      have htoBase : @Iso _ Pseudofunctor.StrongTrans.homCategory
          (hEhom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (fg(A, n + 1, δ, hs)).left t)) (Stack.ofPresheafHom R.toBase) :=
        R.bicategoricalEquivalenceToBase
      have hcompPts := Stack.stackPointsMap_comp_of_iso hEhom
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t)
        (Stack.ofPresheafHom R.toBase) htoBase
      have hcomm : ∀ y : Stack.dmFiniteTypeProperStacks.points
            (Stack.ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩),
          e2'.symm (Stack.stackPointsMap
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t)
            (hequiv y)) = Points.map R.toBase (eR.symm y) := by
        intro y
        induction y using Quot.ind with
        | _ q =>
          obtain ⟨S, hS, x⟩ := q
          have hL : e2'.symm (Quot.mk _ ⟨S, hS,
              ((Stack.ofPresheafHom R.toBase).app (LocallyDiscrete.mk (op S))).toFunctor.obj x⟩) =
              Points.mk ⟨S, hS, R.toBase.app (op S) x.down.as⟩ := by
            show e2.symm (Quot.mk _ ⟨S, hS,
                ((Stack.ofPresheafHom R.toBase).app (LocallyDiscrete.mk (op S))).toFunctor.obj x⟩) =
                Points.mk ⟨S, hS, R.toBase.app (op S) x.down.as⟩
            rw [Homeomorph.symm_apply_eq, he2]
            congr 1
          have hR2 : eR.symm (Quot.mk _ ⟨S, hS, x⟩) = Points.mk ⟨S, hS, x.down.as⟩ := by
            rw [Homeomorph.symm_apply_eq, heR]
            congr 1
          have hmap : Points.map R.toBase (Points.mk ⟨S, hS, x.down.as⟩) =
              Points.mk ⟨S, hS, R.toBase.app (op S) x.down.as⟩ := Stack.Points.map_mk _ _
          have hstep : Stack.stackPointsMap
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t)
                (hequiv (Quot.mk _ ⟨S, hS, x⟩)) =
              Stack.stackPointsMap (Stack.ofPresheafHom R.toBase) (Quot.mk _ ⟨S, hS, x⟩) :=
            congrFun hcompPts _
          calc e2'.symm (Stack.stackPointsMap _
                (hequiv (Quot.mk _ ⟨S, hS, x⟩)))
              = e2'.symm (Quot.mk _ ⟨S, hS,
                  ((Stack.ofPresheafHom R.toBase).app (LocallyDiscrete.mk (op S))).toFunctor.obj x⟩) := by
                rw [hstep, Stack.stackPointsMap_mk]
            _ = Points.map R.toBase (eR.symm (Quot.mk _ ⟨S, hS, x⟩)) := by
                rw [hL, hR2, hmap]
      intro s hsClosed
      have h1 : IsClosed (Points.map R.toBase ''
          (⇑eR.symm '' (⇑hequiv.symm '' s))) :=
        hclosedPts _ ((eR.symm.isClosed_image).mpr ((hequiv.symm.isClosed_image).mpr hsClosed))
      have h2 : Points.map R.toBase '' (⇑eR.symm '' (⇑hequiv.symm '' s)) =
          ⇑e2'.symm '' (Stack.stackPointsMap
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t) '' s) := by
        rw [← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
        congr 1
        funext y
        have hy := hcomm (hequiv.symm y)
        rw [Homeomorph.apply_symm_apply] at hy
        exact hy.symm
      have h3 : IsClosed (⇑e2'.symm '' (Stack.stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t) '' s)) :=
        h2 ▸ h1
      have h4 : ⇑e2' '' (⇑e2'.symm '' (Stack.stackPointsMap
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t) '' s)) =
          Stack.stackPointsMap
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (fg(A, n + 1, δ, hs)).left t) '' s := by
        rw [← Set.image_comp]
        have hcid : (⇑e2' ∘ ⇑e2'.symm) = id :=
          funext fun y => Homeomorph.apply_symm_apply e2' y
        rw [hcid, Set.image_id]
      exact h4 ▸ (e2'.isClosed_image).mpr h3
    have hfgDM : IsProperMorphismDMStacks (stableMapDMRealization_dm A (n + 2) δ)
        (stableMapDMRealization_dm A (n + 1) δ) (fg(A, n + 1, δ, hs)) :=
      IsProperMorphismDMStacks.of_isClosedMap _ _ _ hclosed
    have hsqO : IsTwoCartesian c.ambientMap.left (schemeOverStackMap c.ambientProj).left
        (fg(A, n + 1, δ, hs)).left c.ambientChart.left := by
      rw [schemeOverStackMap_left]; exact c.ambientSquare hs
    have hproperDM : IsProperMorphismDMStacks c.hambientCurve c.hambientBase
        (schemeOverStackMap c.ambientProj) :=
      Stack.isProperMorphismDMStacks_of_isTwoCartesian _ _ c.hambientCurve c.hambientBase
        hfgDM hsqO
    have hproper : IsProper c.ambientProj.left :=
      Stack.isProper_of_schemeOverStackMap c.ambientProj hproperDM
    haveI := hproper
    -- Pure relative dimension, descended from an étale atlas.
    obtain ⟨⟨U, p, hpE, hpS⟩, hpureU⟩ :=
      hpureDM c.ambientBase.left (Pseudofunctor.StrongTrans.id _)
    let hpΦ : (schemeStack U).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} (schemeStackMap c.ambientProj.left)
          (Pseudofunctor.StrongTrans.id _) := p
    let g : U ⟶ c.ambientCurve.left := yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj U) (Y := yoneda.obj c.ambientCurve.left)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (schemeStackMap c.ambientProj.left)
        (Pseudofunctor.StrongTrans.id _))))
    have hcomp : PureRelativeDimension 1 (g ≫ c.ambientProj.left) := by
      have h := hpureU U p hpE hpS
      have hiso : @Iso _ Pseudofunctor.StrongTrans.homCategory
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap c.ambientProj.left) (Pseudofunctor.StrongTrans.id _)))
          ((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (schemeStackMap c.ambientProj.left) (Pseudofunctor.StrongTrans.id _))).vcomp
            (schemeStackMap c.ambientProj.left)) :=
        (Bicategory.whiskerLeftIso hpΦ (Bicategory.rightUnitor _).symm) ≪≫
        (Bicategory.whiskerLeftIso hpΦ (TauCeti.Stack.twoFiberProduct.iso _ _).symm) ≪≫
        (Bicategory.associator hpΦ _ _).symm
      have heq := Stack.preimage_homOfStrongTrans_eq_of_iso hiso
      rw [Stack.preimage_homOfStrongTrans_comp_schemeStackMap] at heq
      exact heq ▸ h
    have hsectGen : ∀ {P : BaseHomProperty.{0}} {X Y W : SchPseudofunctor.{0}}
        {φ : X ⟶ Y}
        {a : W.StrongTrans (TauCeti.Stack.twoFiberProduct.{1, 0} φ (𝟙 Y))},
        IsGroupoidValued X → IsRepresentableWith P a → IsRepresentableWith P
          (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} φ (𝟙 Y))) := by
      intro P X Y W φ a hX ha
      exact Stack.isRepresentableWith_comp_of_section _ a _
        (TauCeti.Stack.twoFiberProduct.lift φ (𝟙 Y)
          (𝟙 X) φ ((Bicategory.leftUnitor φ) ≪≫ (Bicategory.rightUnitor φ).symm))
        (fun b => by
          haveI : (((𝟙 Y) : Y ⟶ Y).app ⟨b⟩).toFunctor.IsEquivalence :=
            inferInstanceAs (CategoryTheory.Functor.IsEquivalence (𝟭 (Y.obj ⟨b⟩)))
          haveI : ((TauCeti.Stack.twoFiberProduct.fst φ
              (𝟙 Y)).app ⟨b⟩).toFunctor.IsEquivalence :=
            inferInstance
          exact ⟨inferInstance, inferInstance⟩)
        (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _)
        hX ha
    have hsect : ∀ {P : BaseHomProperty.{0}} {a : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{1, 0} (schemeStackMap c.ambientProj.left)
          (Pseudofunctor.StrongTrans.id _))},
        IsRepresentableWith P a → IsRepresentableWith P
          (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (schemeStackMap c.ambientProj.left) (Pseudofunctor.StrongTrans.id _))) :=
      fun ha => hsectGen (by intro b; infer_instance) ha
    have hssm : schemeStackMap g = p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
        (schemeStackMap c.ambientProj.left) (Pseudofunctor.StrongTrans.id _)) :=
      (Stack.delta_flat_strongTrans_eq_schemeStackMap_public _).symm
    have hgE : Etale g :=
      Stack.etale_of_isRepresentableWith_etale_schemeStackMap g (by rw [hssm]; exact hsect hpE)
    have hgS : Surjective g :=
      surjective_of_isRepresentableWith_schemeStackMap g (by rw [hssm]; exact hsect hpS)
    haveI : Etale g := hgE
    have hpure : PureRelativeDimension 1 c.ambientProj.left :=
      Stack.pureRelativeDimension_of_etale_surjective_comp g c.ambientProj.left hgS hcomp
    haveI := hpure
    have hrel : Stacks.AlgebraicGeometry.RelativeDimension c.ambientProj.left 1 :=
      Stack.stacksRelativeDimension_of_pureRelativeDimension _ _
    exact ⟨inferInstance, hflat, hproper, hrel, hpure⟩
  · -- The unstable case: the stable-map stack to `A` is empty.
    push_neg at hs
    obtain ⟨hδ, hn⟩ := hs
    subst hδ
    by_cases hne : Nonempty ↥c.ambientBase.left
    · exfalso
      obtain ⟨H, hH⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety A
      obtain ⟨N, j, hj, -⟩ :=
        HodgeAtoms.isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
      haveI : AlgebraicGeometry.IsClosedImmersion j.left := hj
      have hempty := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} A (n + 1) 0
        (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A (n + 1) 0)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} A (n + 1) 0) N j
        (by dsimp only; simp; omega)).1
      have hobj := (c.ambientChart.left.app ⟨op c.ambientBase.left⟩).toFunctor.obj
        ⟨⟨𝟙 c.ambientBase.left⟩⟩
      obtain ⟨⟨U, x⟩, hx⟩ := hobj
      have hx' : U.left = c.ambientBase.left := hx
      exact (hempty U (by rw [hx']; exact hne)).false x
    · haveI : IsEmpty ↥c.ambientBase.left := ⟨fun x => hne ⟨x⟩⟩
      haveI : IsEmpty ↥c.ambientCurve.left := ⟨fun x => hne ⟨c.ambientProj.left x⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · infer_instance
      · infer_instance
      · infer_instance
      · intro s hsne
        obtain ⟨x⟩ := hsne
        exact (IsEmpty.false (c.ambientProj.left.fiberι s x)).elim
      · exact ⟨fun y => (IsEmpty.false y).elim⟩

end HodgeAtoms
