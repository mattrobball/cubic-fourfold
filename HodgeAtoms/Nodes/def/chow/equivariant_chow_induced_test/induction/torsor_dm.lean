module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim

import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.unit_torsor_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.finite_of_atlas_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_atlas_compact_refinement
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.qs_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_projection_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_left_quasiCompact
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_lift_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

universe uE vE

set_option backward.isDefEq.respectTransparency false in
/-- Strong transformations whose total functors become isomorphic after a
fully faithful functor out of the total category are isomorphic, over
schemes in a general universe. -/
theorem nonemptyStrongTransIso_of_totalComp
    {P Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {E : Type uE} [Category.{vE} E]
    (L : Q.CoGrothendieck ⥤ E) [L.Full] [L.Faithful] {u' v : P ⟶ Q}
    (θ : Pseudofunctor.CoGrothendieck.map u' ⋙ L ≅
      Pseudofunctor.CoGrothendieck.map v ⋙ L) :
    Nonempty (u' ≅ v) := by
  obtain ⟨eta, -⟩ := exists_natIso_lift L θ
  have hetaBase : ∀ x, (eta.hom.app x).base = 𝟙 x.base := fun x =>
    HodgeAtoms.forget_auto_trivial _ (Functor.isoWhiskerRight eta
      (Pseudofunctor.CoGrothendieck.forget _)) x
  obtain ⟨sigma, -⟩ := exists_strongTransIso_of_total u' v eta hetaBase
  exact ⟨sigma⟩

set_option backward.isDefEq.respectTransparency false in
/-- A map to the coherent action quotient whose total functor corresponds to
the marked unit under the presentation equivalences is isomorphic to the
chosen quotient atlas map. This is `atlasMap_iso_of_total` at a general
scheme universe. -/
theorem stackActionQuotientAtlasMap_iso_of_total {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let P := stackActionQuotientSlicePresentation G X A
    let j := (stackActionQuotient_unit_marked_exists G X A).choose
    (Pseudofunctor.CoGrothendieck.map j ⋙ P.2.val.functor ≅ Φ) →
    (Pseudofunctor.CoGrothendieck.map k ⋙
      (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor) ≅
      sliceExtensionTotalComparison X.val ⋙ Φ) →
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
      (G := (stackActionQuotient G X A).X.toSchPseudofunctor))
        k (stackActionQuotientAtlasMap G X A).left) := by
  intro P j theta eK
  have := sliceExtensionTotalComparison_isEquivalence P.1
  let L := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let ff := Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G X A).left
  obtain ⟨i⟩ := atlasMap_totalComparison G X A
  let eAtlas : ff ⋙ L ≅ sliceExtensionTotalComparison X.val ⋙ Φ :=
    (Functor.associator ff (sliceExtensionTotalComparison P.1) P.2.val.functor).symm ≪≫
      Functor.isoWhiskerRight i P.2.val.functor ≪≫
      Functor.associator (sliceExtensionTotalComparison X.val)
        (Pseudofunctor.CoGrothendieck.map j) P.2.val.functor ≪≫
      Functor.isoWhiskerLeft (sliceExtensionTotalComparison X.val) theta
  exact nonemptyStrongTransIso_of_totalComp L (eK ≪≫ eAtlas.symm)

set_option backward.isDefEq.respectTransparency false in
/-- A stack with a split torus action whose quotient is a separated
finite-type Deligne--Mumford stack is itself one: the unit map to the
quotient is a torus torsor, pulled back over a quasi-compact étale atlas
of the quotient. -/
theorem isSeparatedDMFiniteType_of_torusQuotient
    (W : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val)
    (M : StackOver (Spec (CommRingCat.of k)))
    (hM : IsSeparatedDMFiniteType M)
    (e : StackOver.Hom (stackActionQuotient Tgrp W A) M)
    (he : ∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence) :
    IsSeparatedDMFiniteType (StackOver.ofSlice W.val W.property.1 W.property.2) := by
  classical
  -- The quotient is separated DM finite type, by fibrewise equivalence invariance.
  have hfe : e.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mpr (fun T => he (op T))
  obtain ⟨e', he'⟩ := equivalence_invariance_inverse e hfe
  have hQ : IsSeparatedDMFiniteType (stackActionQuotient Tgrp W A) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv e' he' hM
  -- A quasi-compact étale atlas of the quotient.
  have hQcomp :
      @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology
        (stackActionQuotient Tgrp W A).X) := by
    obtain ⟨-, A0, hqc, -⟩ :=
      (dmFiniteTypeProperStacks_isFiniteTypeStack_iff
        (stackActionQuotient Tgrp W A)).1 hQ.2.2
    have hqcI : QuasiCompact ((stackActionQuotient Tgrp W A).atlasStr A0) := hqc
    have hA0comp : CompactSpace A0.U :=
      QuasiCompact.compactSpace_of_compactSpace
        ((stackActionQuotient Tgrp W A).atlasStr A0)
    have h := points_atlas_and_space_agreement.2 A0
    let f : A0.U → dmFiniteTypeProperStacks.points (stackActionQuotient Tgrp W A).X :=
      dmFiniteTypeProperStacks.pointOfScheme (stackActionQuotient Tgrp W A).X A0.U A0.map
    have hfc : @Continuous _ _ inferInstance
        (dmFiniteTypeProperStacks.pointsTopology (stackActionQuotient Tgrp W A).X) f := h.1
    have hfs : Function.Surjective f := h.2.2
    let _ : TopologicalSpace
        (dmFiniteTypeProperStacks.points (stackActionQuotient Tgrp W A).X) :=
      dmFiniteTypeProperStacks.pointsTopology (stackActionQuotient Tgrp W A).X
    have hcomp : IsCompact (Set.univ :
        Set (dmFiniteTypeProperStacks.points (stackActionQuotient Tgrp W A).X)) := by
      have himg : IsCompact (f '' (Set.univ : Set A0.U)) :=
        (isCompact_univ (X := A0.U)).image hfc
      have hrange : f '' (Set.univ : Set A0.U) = Set.univ := by
        rw [Set.image_univ]
        exact Set.range_eq_univ.mpr hfs
      rwa [hrange] at himg
    exact isCompact_univ_iff.mp hcomp
  have hQqs := qcqsDiagonal_of_separated_over_field (stackActionQuotient Tgrp W A)
    hQ.1 hQ.2.1
  obtain ⟨Asch, a_atlas, hAcomp, _hAqs, haE, haS⟩ :=
    existsQuasiCompactEtaleAtlas hQ.1 hQcomp hQqs
  have haSm : IsRepresentableWith (HoldsViaSome @Smooth) a_atlas := by
    refine ⟨haE.1, haE.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := haE.2.2 T t
    exact ⟨R, π, inferInstance⟩
  -- The unit square for the quotient, with a common neutral map.
  have hd : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) r
  have hsm : Smooth (Grp.X Tgrp).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  obtain ⟨v, t, hv, htvals⟩ := stackActionQuotient_unit_isTwoCartesian Tgrp W A
  have ht : ∀ {B : Over (Spec (CommRingCat.of k))}
      (P : QuotientStackObj (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) B)
      (c : StackInGroupoids.Hom (schemeStack B.left)
        (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X),
      Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
        (show (quotientStackOver (Grp.X Tgrp)
          (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor.obj
            ⟨op B.left⟩ from SliceExtension.mk B.hom P)) →
      IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t c := by
    let a0 : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k)))
        (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X :=
      quotientAtlasMap (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    obtain ⟨N, s, hs, _, ha⟩ := quotientAtlasMap_point (Grp.X Tgrp)
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (𝟙 (Spec (CommRingCat.of k)))
    obtain ⟨i⟩ := torsor_classifyingMap_total_iso Tgrp N a0 ⟨eqToIso ha⟩ t htvals
    have := (quotientStackOver (Grp.X Tgrp)
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.isGroupoid (Spec (CommRingCat.of k))
    have m := (i.hom.as.app ⟨op (Spec (CommRingCat.of k))⟩).toNatTrans.app ⟨⟨s.left⟩⟩
    have h₁ : s.left ≫ N.π.left = 𝟙 (Spec (CommRingCat.of k)) :=
      congrArg CommaMorphism.left hs
    have h₂ : s.left ≫ N.E.hom = 𝟙 (Spec (CommRingCat.of k)) :=
      (Over.w s).trans (Category.id_comp _)
    have compare : ∀ (x y : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)),
        x = 𝟙 (Spec (CommRingCat.of k)) → y = 𝟙 (Spec (CommRingCat.of k)) →
        ((a0.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶
          (t.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj ⟨⟨y⟩⟩) →
        Nonempty ((a0.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of k))⟩⟩ ≅
          (t.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of k))⟩⟩) := by
      rintro _ _ rfl rfl f
      have : IsIso f := IsGroupoid.all_isIso f
      exact ⟨asIso f⟩
    obtain ⟨j⟩ := compare _ _ h₁ h₂ m
    intro B P c hc
    exact torsor_total_isTwoCartesian (Grp.X Tgrp) P c hc N s hs t ⟨j.symm ≪≫ eqToIso ha⟩
  let f : StackOver.Hom (StackOver.ofSlice W.val W.property.1 W.property.2)
      (stackActionQuotient Tgrp W A) :=
    StackOver.Hom.mk' v (by
      intro T x
      obtain ⟨cell⟩ := hv.twoCell
      have happ : ((stackActionQuotientForget Tgrp W A).left.app ⟨op T⟩).toFunctor.obj
            ((v.app ⟨op T⟩).toFunctor.obj x) ⟶
          (t.app ⟨op T⟩).toFunctor.obj
            (((StackOver.ofSlice W.val W.property.1 W.property.2).toBase.app
              ⟨op T⟩).toFunctor.obj x) :=
        (cell.hom.as.app ⟨op T⟩).toNatTrans.app x
      have hmap := (((quotientStackOver (Grp.X Tgrp)
          (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase.app ⟨op T⟩).toFunctor.map happ)
      have hpt := hom_eq (yoneda.obj (Spec (CommRingCat.of k))) hmap
      have hL : (stackActionQuotient Tgrp W A).str ((v.app ⟨op T⟩).toFunctor.obj x) =
          pt (yoneda.obj (Spec (CommRingCat.of k)))
            (((quotientStackOver (Grp.X Tgrp)
              (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase.app ⟨op T⟩).toFunctor.obj
              (((stackActionQuotientForget Tgrp W A).left.app ⟨op T⟩).toFunctor.obj
                ((v.app ⟨op T⟩).toFunctor.obj x))) := by
        show pt (yoneda.obj (Spec (CommRingCat.of k)))
            (((stackActionQuotient Tgrp W A).toBase.app ⟨op T⟩).toFunctor.obj
              ((v.app ⟨op T⟩).toFunctor.obj x)) = _
        have hcomm : (stackActionQuotientForget Tgrp W A).left.vcomp
              (quotientStackOver (Grp.X Tgrp)
                (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase =
            (stackActionQuotient Tgrp W A).toBase :=
          Over.w (stackActionQuotientForget Tgrp W A)
        rw [← hcomm]
        rfl
      have hR : pt (yoneda.obj (Spec (CommRingCat.of k)))
            (((quotientStackOver (Grp.X Tgrp)
              (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase.app ⟨op T⟩).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj
                (((StackOver.ofSlice W.val W.property.1 W.property.2).toBase.app
                  ⟨op T⟩).toFunctor.obj x))) =
          (StackOver.ofSlice W.val W.property.1 W.property.2).str x := by
        set s0 := (StackOver.ofSlice W.val W.property.1 W.property.2).str x with hs0
        have hy : (((StackOver.ofSlice W.val W.property.1 W.property.2).toBase.app
              ⟨op T⟩).toFunctor.obj x) =
            (⟨⟨s0⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ Spec (CommRingCat.of k)))) := rfl
        rw [hy]
        obtain ⟨e0, h0, htot⟩ := htvals T s0
        have hX : (totalProj (quotientSlice (Grp.X Tgrp)
              (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).obj
            ((sliceExtensionTotalComparison (quotientSlice (Grp.X Tgrp)
              (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj (⟨⟨s0⟩⟩ :
                ULift.{u + 1} (Discrete (T ⟶ Spec (CommRingCat.of k))))⟩) = T :=
          Functor.congr_obj (totalComparison_forget (quotientSlice (Grp.X Tgrp)
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) _
        have hY : (totalProj (quotientSlice (Grp.X Tgrp)
              (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).obj
            ((trivialTorsorFunctor Tgrp).obj (Over.mk s0)) = T :=
          congrArg Over.left (Functor.congr_obj
            (trivialTorsorFunctor_forget (G := Tgrp)) (Over.mk s0))
        have hlift : (totalProj (quotientSlice (Grp.X Tgrp)
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).IsHomLift (𝟙 T) e0.hom :=
          IsHomLift.of_fac' _ _ _ hX hY (by
            rw [htot, Category.id_comp, eqToHom_trans])
        have hg := SliceExtension.g_eq_of_hom
          (F := quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
          (φ := Functor.Fiber.homMk (totalProj (quotientSlice (Grp.X Tgrp)
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) T e0.hom)
        have htriv : SliceExtension.g ⟨(trivialTorsorFunctor Tgrp).obj (Over.mk s0), hY⟩ =
            s0 := by
          have h2eq : ((trivialTorsorFunctor Tgrp).obj (Over.mk s0)).base =
              Over.mk s0 :=
            Functor.congr_obj (trivialTorsorFunctor_forget (G := Tgrp)) (Over.mk s0)
          have hbe := SliceExtension.base_eq
            ⟨(trivialTorsorFunctor Tgrp).obj (Over.mk s0), hY⟩
          rw [h2eq] at hbe
          injection hbe with _ _ hh
          exact hh.symm
        change SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj (⟨⟨s0⟩⟩ :
          ULift.{u + 1} (Discrete (T ⟶ Spec (CommRingCat.of k))))) = s0
        exact hg.trans htriv
      exact hL.trans (hpt.trans hR))
  -- The torsor over the atlas scheme classifying the pulled-back atlas point.
  let q := stackActionQuotientForget Tgrp W A
  let c := a_atlas.vcomp q.left
  let x := (a_atlas.app ⟨op Asch⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (Asch ⟶ Asch)) from ⟨⟨𝟙 Asch⟩⟩)
  let y := (q.left.app ⟨op Asch⟩).toFunctor.obj x
  let s := SliceExtension.g y
  let P : QuotientStackObj (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (Over.mk s) :=
    (SliceExtension.base_eq y).symm ▸ y.1.fiber
  have hP := ht P c ⟨eqToIso (SliceExtension.mk_eta y).symm⟩
  let PB := twoFibreProductStack v a_atlas
  let p : StackInGroupoids.Hom PB
      (StackOver.ofSlice W.val W.property.1 W.property.2).X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v a_atlas
  let l : StackInGroupoids.Hom PB (schemeStack Asch) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v a_atlas
  have hsquare : IsTwoCartesian p l v a_atlas :=
    ⟨stackTwoFibreProductCartesianSquare v a_atlas, rfl, HEq.rfl, HEq.rfl⟩
  have hout : IsTwoCartesian (p.vcomp
        (StackOver.ofSlice W.val W.property.1 W.property.2).toBase) l t c :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hv) hsquare rfl rfl
  obtain ⟨eS, heqv, ⟨iM, hiM⟩, _jM, -⟩ := exists_apex_equivalence_both_edges hP hout
  -- The pulled-back square over the atlas, transported along the apex equivalence.
  have he_fib : eS.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff eS).mpr (fun T => heqv (op T))
  have h1 := isTwoCartesian_vcomp_fiberwiseEquiv he_fib hsquare
  have h2 := isTwoCartesian_swap h1
  obtain ⟨iIso⟩ := nonempty_iso_of_modification_isIso iM hiM
  have h3 := isTwoCartesian_of_iso_top_bot iIso (Iso.refl _) h2
  have hsqE : IsTwoCartesian (eS.vcomp p) (schemeStackMap P.π.left) v a_atlas :=
    isTwoCartesian_swap h3
  -- Instances: the atlas scheme is compact, and the torsor projection is
  -- separated, quasi-compact and locally of finite type.
  have hAcompI : CompactSpace Asch := hAcomp
  have hQC1 : QuasiCompact
      ((stackActionQuotient Tgrp W A).atlasStr ⟨Asch, a_atlas, haSm, haS⟩) :=
    inferInstance
  have hLFT1 : LocallyOfFiniteType
      ((stackActionQuotient Tgrp W A).atlasStr ⟨Asch, a_atlas, haSm, haS⟩) :=
    IntegralSubstack.chart_locallyOfFiniteType (stackActionQuotient Tgrp W A) hQ.2.2
      Asch a_atlas haE
  have hSep : IsSeparated P.π.left :=
    @fppfTorsor_projection_isSeparated _ (Grp.X Tgrp) _ P.E _ P.act P.π P.isTorsor _
  have hQC2 : QuasiCompact P.π.left :=
    @fppfTorsor_left_quasiCompact _ (Grp.X Tgrp) _ P.E _ P.act P.π P.isTorsor _
  have hsmπ : Smooth P.π.left :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
      (@fppfTorsor_smoothOfRelativeDimension _ (Grp.X Tgrp) _ _ _ P.act P.π P.isTorsor r hd) |>.1
  have hSm : Smooth P.π.left := hsmπ
  have hLFP : LocallyOfFinitePresentation P.π.left :=
    AlgebraicGeometry.instLocallyOfFinitePresentationOfSmooth P.π.left
  have hLFT2 : LocallyOfFiniteType P.π.left :=
    AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation P.π.left
  exact isSeparatedDMFiniteType_of_atlas_square (stackActionQuotient Tgrp W A) _
    hQ f a_atlas haE haS haSm P.π.left (eS.vcomp p) hsqE

end HodgeAtoms.Stack
