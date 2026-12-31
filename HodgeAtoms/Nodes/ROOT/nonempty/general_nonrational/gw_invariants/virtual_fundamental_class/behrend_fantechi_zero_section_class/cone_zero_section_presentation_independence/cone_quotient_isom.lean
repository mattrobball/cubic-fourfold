module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.ConeStackPresentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.cone_isom_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_action_square
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- Over a cone-stack presentation chart, the Isom space of two maps to the
restricted cone stack over one chart point is separated, quasi-compact and
locally of finite type over the test scheme. -/
theorem coneU_isomSpace_properties
    {Y : StackOver (Spec (CommRingCat.of ℂ))} {Ecal : StackInGroupoids.{0}}
    {cone : PresentationCompatibleClosedSubconeStack Y Ecal}
    {U : Scheme.{0}} {u : StackInGroupoids.Hom (schemeStack U) Y.X}
    (pres : ConeStackPresentation cone.p U u)
    {Q : Scheme.{0}} {s : Q ⟶ U}
    (aa bb : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack cone.p u))
    (haa : Nonempty (aa ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} cone.p u ≅
      HodgeAtoms.schemeStackMap s))
    (hbb : Nonempty (bb ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} cone.p u ≅
      HodgeAtoms.schemeStackMap s))
    (halg : IsAlgebraicSpace (StacksBridge.isomPointwise aa bb)) :
    IsSeparatedHom (StacksBridge.isomPointwiseToBase aa bb) ∧
      IsQuasiCompactHom (StacksBridge.isomPointwiseToBase aa bb) ∧
      HoldsViaSome @LocallyOfFiniteType (StacksBridge.isomPointwiseToBase aa bb) := by
  classical
  set C₁ : Scheme.{0} := gradedConeScheme pres.B with hC₁def
  letI : AddModObj ((MorphismProperty.Over.forget @AlgebraicGeometry.IsAffineHom ⊤ U).obj
      ((totalSpaceScheme U).obj ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩))
      (Over.mk (gradedConeProj pres.B)) := pres.action
  set Gv : Over U := (MorphismProperty.Over.forget @AlgebraicGeometry.IsAffineHom ⊤ U).obj
    ((totalSpaceScheme U).obj ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩) with hGvdef
  letI : AddGrpObj Gv := addGrpObjTotalSpaceScheme ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩
  obtain ⟨alphaPB, hαbij⟩ := IsAddActionGroupoidPresentation.exists_pullHom_bijective Gv
    (Over.mk (gradedConeProj pres.B)) pres.actionGroupoid
  -- First lift of `aa` to the cone scheme.
  obtain ⟨Ra, hRaSmooth⟩ := pres.isSmooth_π_pullback.2.2 Q aa
  obtain ⟨Ra2, hRa2Surj⟩ := pres.isSurjective_π_pullback.2.2 Q aa
  have hRaSurj : HoldsViaSome @Surjective Ra.toBase :=
    holdsViaSome_toBase_of_spaceRep_iso hRa2Surj
  obtain ⟨πa, hπa⟩ := hRaSmooth
  set e₁ : πa.U ⟶ Q := yoneda.preimage (πa.a ≫ Ra.toBase) with he₁def
  set xa₁ : πa.U ⟶ C₁ := yoneda.preimage (πa.a ≫ Ra.toSource) with hxa₁def
  have he₁smooth : Smooth e₁ := hπa
  have he₁surj : Surjective e₁ :=
    (holdsViaEvery_iff_forall _).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) Ra.isAlgebraicSpace _).mp
        hRaSurj) πa
  -- Second lift, of `bb` restricted along `e₁`.
  obtain ⟨Rb, hRbSmooth⟩ := pres.isSmooth_π_pullback.2.2 πa.U
    ((HodgeAtoms.schemeStackMap e₁).vcomp bb)
  obtain ⟨Rb2, hRb2Surj⟩ := pres.isSurjective_π_pullback.2.2 πa.U
    ((HodgeAtoms.schemeStackMap e₁).vcomp bb)
  have hRbSurj : HoldsViaSome @Surjective Rb.toBase :=
    holdsViaSome_toBase_of_spaceRep_iso hRb2Surj
  obtain ⟨πb, hπb⟩ := hRbSmooth
  set e₂ : πb.U ⟶ πa.U := yoneda.preimage (πb.a ≫ Rb.toBase) with he₂def
  set xb : πb.U ⟶ C₁ := yoneda.preimage (πb.a ≫ Rb.toSource) with hxbdef
  set xa : πb.U ⟶ C₁ := e₂ ≫ xa₁ with hxadef
  set e : πb.U ⟶ Q := e₂ ≫ e₁ with hedef
  have he₂smooth : Smooth e₂ := hπb
  have he₂surj : Surjective e₂ :=
    (holdsViaEvery_iff_forall _).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) Rb.isAlgebraicSpace _).mp
        hRbSurj) πb
  have hesmooth : Smooth e := by
    haveI := he₁smooth
    haveI := he₂smooth
    rw [hedef]
    infer_instance
  have hesurj : Surjective e := by
    haveI := he₁surj
    haveI := he₂surj
    rw [hedef]
    infer_instance
  haveI : Smooth e := hesmooth
  haveI : Surjective e := hesurj
  have hseq : ∀ {W C : Scheme.{0}} (w : W ⟶ C),
      schemePt w = StacksBridge.mapObj w := by
    intro W C w
    rw [schemePt_eq_mk, StacksBridge.mapObj_eq]
  have hpt_ofP : ∀ {W C U : Scheme.{0}} (w : W ⟶ C) (φ : C ⟶ U),
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map φ)).app ⟨op W⟩).toFunctor.obj
        (schemePt w) = schemePt (w ≫ φ) := by
    intro W C U w φ
    rw [hseq, hseq, StacksBridge.mapObj_eq, StacksBridge.mapObj_eq]; try rfl
  have hpt_smap : ∀ {W C U : Scheme.{0}} (w : W ⟶ C) (φ : C ⟶ U),
      ((HodgeAtoms.schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt w) =
        schemePt (w ≫ φ) := by
    intro W C U w φ
    rw [hseq, hseq, StacksBridge.mapObj_eq, StacksBridge.mapObj_eq,
      HodgeAtoms.schemeStackMap_def]; try rfl
  have hxaU : xa ≫ gradedConeProj pres.B = e ≫ s := by
    obtain ⟨e_snd⟩ := pres.π_pullback_snd
    obtain ⟨e_aa⟩ := haa
    set pa_pt : Ra.space.obj (op πb.U) := πa.a.app (op πb.U) e₂ with hpa_pt
    have hfst : (Ra.objOf pa_pt).fst = schemePt xa := by
      rw [Ra.objOf_fst]
      congr 1
      have hcomp : Ra.toSource.app (op πb.U) pa_pt =
          (πa.a ≫ Ra.toSource).app (op πb.U) e₂ := rfl
      rw [hcomp]
      have hmap : πa.a ≫ Ra.toSource = yoneda.map xa₁ := by
        rw [hxa₁def, yoneda.map_preimage]
      rw [hmap]
      show e₂ ≫ xa₁ = xa
      rw [hxadef]
    have hsnd : (Ra.objOf pa_pt).snd = schemePt e := by
      rw [Ra.objOf_snd]
      congr 1
      have hcomp : Ra.toBase.app (op πb.U) pa_pt =
          (πa.a ≫ Ra.toBase).app (op πb.U) e₂ := rfl
      rw [hcomp]
      have hmap : πa.a ≫ Ra.toBase = yoneda.map e₁ := by
        rw [he₁def, yoneda.map_preimage]
      rw [hmap]
      show e₂ ≫ e₁ = e
      rw [hedef]
    have iso_a : (pres.π_pullback.app ⟨op πb.U⟩).toFunctor.obj (schemePt xa) ≅
        (aa.app ⟨op πb.U⟩).toFunctor.obj (schemePt e) := by
      rw [← hfst, ← hsnd]
      exact (Ra.objOf pa_pt).iso
    have iso1 := (TauCeti.Stack.twoFiberProduct.snd cone.p u).app ⟨op πb.U⟩ |>.toFunctor.mapIso iso_a
    have iso2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_aa ⟨op πb.U⟩)).app
      (schemePt e)
    have iso3 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_snd ⟨op πb.U⟩)).app
      (schemePt xa)
    have iso_total : @schemePt U (op πb.U) (xa ≫ gradedConeProj pres.B) ≅ @schemePt U (op πb.U) (e ≫ s) := by
      rw [← hpt_ofP xa (gradedConeProj pres.B), ← hpt_smap e s]
      exact iso3.symm.trans (iso1.trans iso2)
    exact eq_of_hom_schemePt iso_total.hom
  have hxbU : xb ≫ gradedConeProj pres.B = e ≫ s := by
    obtain ⟨e_snd⟩ := pres.π_pullback_snd
    obtain ⟨e_bb⟩ := hbb
    set pb_pt : Rb.space.obj (op πb.U) := πb.a.app (op πb.U) (𝟙 πb.U) with hpb_pt
    have hfst : (Rb.objOf pb_pt).fst = schemePt xb := by
      rw [Rb.objOf_fst]
      congr 1
      have hcomp : Rb.toSource.app (op πb.U) pb_pt =
          (πb.a ≫ Rb.toSource).app (op πb.U) (𝟙 πb.U) := rfl
      rw [hcomp]
      have hmap : πb.a ≫ Rb.toSource = yoneda.map xb := by
        rw [hxbdef, yoneda.map_preimage]
      rw [hmap]
      show (𝟙 πb.U) ≫ xb = xb
      rw [Category.id_comp]
    have hsnd : (Rb.objOf pb_pt).snd = schemePt e₂ := by
      rw [Rb.objOf_snd]
      congr 1
      have hcomp : Rb.toBase.app (op πb.U) pb_pt =
          (πb.a ≫ Rb.toBase).app (op πb.U) (𝟙 πb.U) := rfl
      rw [hcomp]
      have hmap : πb.a ≫ Rb.toBase = yoneda.map e₂ := by
        rw [he₂def, yoneda.map_preimage]
      rw [hmap]
      show (𝟙 πb.U) ≫ e₂ = e₂
      rw [Category.id_comp]
    have iso_b := (Rb.objOf pb_pt).iso
    rw [hfst, hsnd] at iso_b
    have hvcomp : (((HodgeAtoms.schemeStackMap e₁).vcomp bb).app ⟨op πb.U⟩).toFunctor.obj
        (schemePt e₂) =
        (bb.app ⟨op πb.U⟩).toFunctor.obj (schemePt (e₂ ≫ e₁)) := by
      show (bb.app ⟨op πb.U⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap e₁).app ⟨op πb.U⟩).toFunctor.obj (schemePt e₂)) = _
      rw [hpt_smap]
    rw [hvcomp] at iso_b
    have iso1 := (TauCeti.Stack.twoFiberProduct.snd cone.p u).app ⟨op πb.U⟩ |>.toFunctor.mapIso iso_b
    have iso2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_bb ⟨op πb.U⟩)).app
      (schemePt e)
    have iso3 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_snd ⟨op πb.U⟩)).app
      (schemePt xb)
    have iso_total : @schemePt U (op πb.U) (xb ≫ gradedConeProj pres.B) ≅ @schemePt U (op πb.U) (e ≫ s) := by
      rw [← hpt_ofP xb (gradedConeProj pres.B), ← hpt_smap e s]
      exact iso3.symm.trans (iso1.trans iso2)
    exact eq_of_hom_schemePt iso_total.hom
  -- The scheme of action arrows between the two lifts.
  set Ph : (MonoidalCategory.tensorObj Gv (Over.mk (gradedConeProj pres.B))).left ⟶
      pullback (gradedConeProj pres.B) (gradedConeProj pres.B) :=
    pullback.lift (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left
      (AddModObj.vadd (M := Gv) (X := Over.mk (gradedConeProj pres.B))).left
      (by
        have h1 := Over.w (CartesianMonoidalCategory.snd Gv
          (Over.mk (gradedConeProj pres.B)))
        have h2 := Over.w (AddModObj.vadd (M := Gv)
          (X := Over.mk (gradedConeProj pres.B)))
        exact h1.trans h2.symm) with hPhdef
  set Ps : πb.U ⟶ pullback (gradedConeProj pres.B) (gradedConeProj pres.B) :=
    pullback.lift xa xb (by rw [hxaU, hxbU]) with hPsdef
  set Z : Scheme.{0} := pullback Ps Ph with hZdef
  set zmap : Z ⟶ πb.U := pullback.fst Ps Ph with hzmapdef
  -- `Z ⟶ πb.U` is separated, quasi-compact and locally of finite type: it is a
  -- closed subscheme of `(πb.U) ×_U Gv`, which is affine and smooth over `πb.U`.
  have hprojAff : IsAffineHom (gradedConeProj pres.B) := by infer_instance
  have hprojSep : IsSeparated (gradedConeProj pres.B) := by infer_instance
  have hGSmooth : Smooth Gv.hom := by
    rw [hGvdef]
    exact SmoothAmbientConeQuotient.smooth_totalSpaceScheme _
  have hGAff : IsAffineHom Gv.hom := by
    rw [hGvdef]
    exact ((totalSpaceScheme U).obj ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩).prop
  set W : Scheme.{0} := pullback (e ≫ s) Gv.hom with hWdef
  set ze : Z ⟶ W := pullback.lift zmap
    (pullback.snd Ps Ph ≫ pullback.fst Gv.hom (gradedConeProj pres.B))
    (by
      have hc1 : pullback.fst Ps Ph ≫ xa =
          pullback.snd Ps Ph ≫
            (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left := by
        have h := congrArg (· ≫ pullback.fst (gradedConeProj pres.B)
          (gradedConeProj pres.B)) (pullback.condition (f := Ps) (g := Ph))
        rw [Category.assoc, Category.assoc, hPsdef, pullback.lift_fst, hPhdef,
          pullback.lift_fst] at h
        exact h
      have hc2 : (pullback.snd Ps Ph ≫ pullback.fst Gv.hom (gradedConeProj pres.B)) ≫
            Gv.hom =
          (pullback.snd Ps Ph ≫
            (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left) ≫
            gradedConeProj pres.B := by
        rw [Category.assoc, pullback.condition (f := Gv.hom)
          (g := gradedConeProj pres.B)]
        have hsnd : pullback.snd Gv.hom (gradedConeProj pres.B) =
            (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left := rfl
        rw [hsnd]
        exact (Category.assoc _ _ _).symm
      calc zmap ≫ (e ≫ s) = pullback.fst Ps Ph ≫ xa ≫ gradedConeProj pres.B := by
            rw [hzmapdef, hxaU]
        _ = (pullback.snd Ps Ph ≫ pullback.fst Gv.hom (gradedConeProj pres.B)) ≫
            Gv.hom := by
            rw [← Category.assoc, hc1, hc2]
        ) with hzedef
  have hc1 : pullback.fst Ps Ph ≫ xa =
      pullback.snd Ps Ph ≫
        (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left := by
    have h := congrArg (· ≫ pullback.fst (gradedConeProj pres.B)
      (gradedConeProj pres.B)) (pullback.condition (f := Ps) (g := Ph))
    rw [Category.assoc, Category.assoc, hPsdef, pullback.lift_fst, hPhdef,
      pullback.lift_fst] at h
    exact h
  have hsndGC : (CartesianMonoidalCategory.snd Gv
      (Over.mk (gradedConeProj pres.B))).left =
      pullback.snd Gv.hom (gradedConeProj pres.B) := rfl
  set γW : W ⟶ pullback Gv.hom (gradedConeProj pres.B) :=
    pullback.lift (pullback.snd (e ≫ s) Gv.hom) (pullback.fst (e ≫ s) Gv.hom ≫ xa)
      (by
        rw [← pullback.condition (f := e ≫ s) (g := Gv.hom)]
        show pullback.fst (e ≫ s) Gv.hom ≫ (e ≫ s) =
          pullback.fst (e ≫ s) Gv.hom ≫ xa ≫ gradedConeProj pres.B
        simp only [Category.assoc, hxaU, hedef]) with hγWdef
  set Ψ₃ : W ⟶ pullback (gradedConeProj pres.B) (gradedConeProj pres.B) :=
    pullback.lift (γW ≫ (AddModObj.vadd (M := Gv)
      (X := Over.mk (gradedConeProj pres.B))).left)
      (pullback.fst (e ≫ s) Gv.hom ≫ xb)
      (by
        have h1 : (γW ≫ (AddModObj.vadd (M := Gv)
            (X := Over.mk (gradedConeProj pres.B))).left) ≫ gradedConeProj pres.B =
            pullback.fst (e ≫ s) Gv.hom ≫ xa ≫ gradedConeProj pres.B := by
          have hw : (AddModObj.vadd (M := Gv)
                (X := Over.mk (gradedConeProj pres.B))).left ≫ gradedConeProj pres.B =
              (CartesianMonoidalCategory.snd Gv
                (Over.mk (gradedConeProj pres.B))).left ≫ gradedConeProj pres.B :=
            (Over.w (AddModObj.vadd (M := Gv)
              (X := Over.mk (gradedConeProj pres.B)))).trans
              (Over.w (CartesianMonoidalCategory.snd Gv
                (Over.mk (gradedConeProj pres.B)))).symm
          have hsnd : (CartesianMonoidalCategory.snd Gv
              (Over.mk (gradedConeProj pres.B))).left =
              pullback.snd Gv.hom (gradedConeProj pres.B) := rfl
          rw [Category.assoc, hw, ← Category.assoc, hsnd, hγWdef, pullback.lift_snd, Category.assoc]
        simp only [h1, Category.assoc, hxaU, hxbU]) with hΨ₃def
  have hze_fst : ze ≫ pullback.fst (e ≫ s) Gv.hom = zmap := by
    rw [hzedef, pullback.lift_fst]
  have hze_snd : ze ≫ pullback.snd (e ≫ s) Gv.hom =
      pullback.snd Ps Ph ≫ pullback.fst Gv.hom (gradedConeProj pres.B) := by
    rw [hzedef, pullback.lift_snd]
  have hγze : ze ≫ γW = pullback.snd Ps Ph := by
    apply pullback.hom_ext
    · show (ze ≫ γW) ≫ pullback.fst Gv.hom (gradedConeProj pres.B) =
        pullback.snd Ps Ph ≫ pullback.fst Gv.hom (gradedConeProj pres.B)
      rw [Category.assoc, hγWdef, pullback.lift_fst, hze_snd]
    · show (ze ≫ γW) ≫ pullback.snd Gv.hom (gradedConeProj pres.B) =
        pullback.snd Ps Ph ≫ pullback.snd Gv.hom (gradedConeProj pres.B)
      rw [Category.assoc, hγWdef, pullback.lift_snd, ← Category.assoc, hze_fst, hzmapdef,
        ← hsndGC, hc1]
  have hcondΨ : ze ≫ Ψ₃ = (zmap ≫ xb) ≫ pullback.diagonal (gradedConeProj pres.B) := by
    apply pullback.hom_ext
    · have h1 : ze ≫ Ψ₃ ≫ pullback.fst (gradedConeProj pres.B) (gradedConeProj pres.B) =
          zmap ≫ xb := by
        rw [hΨ₃def, pullback.lift_fst, ← Category.assoc, hγze]
        have h := congrArg (· ≫ pullback.snd (gradedConeProj pres.B)
          (gradedConeProj pres.B)) (pullback.condition (f := Ps) (g := Ph))
        rw [Category.assoc, Category.assoc, hPsdef, pullback.lift_snd, hPhdef,
          pullback.lift_snd] at h
        exact h.symm
      simp only [Category.assoc]
      rw [h1]
      simp only [pullback.diagonal_fst, Category.comp_id]
    · have h2 : ze ≫ Ψ₃ ≫ pullback.snd (gradedConeProj pres.B) (gradedConeProj pres.B) =
          zmap ≫ xb := by
        rw [hΨ₃def, pullback.lift_snd, ← Category.assoc, hze_fst]
      simp only [Category.assoc]
      rw [h2]
      simp only [pullback.diagonal_snd, Category.comp_id]
  have hzeclosed : AlgebraicGeometry.IsClosedImmersion ze := by
    have hpb : IsPullback ze (zmap ≫ xb) Ψ₃ (pullback.diagonal (gradedConeProj pres.B)) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcondΨ ?_ ?_ ?_ ?_)
      · intro t
        have hsnd2 : t.fst ≫ pullback.fst (e ≫ s) Gv.hom ≫ xb = t.snd := by
          have h := congrArg (· ≫ pullback.snd (gradedConeProj pres.B)
            (gradedConeProj pres.B)) t.condition
          simpa only [hΨ₃def, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
            Category.comp_id] using h
        have hsnd1 : t.fst ≫ γW ≫ (AddModObj.vadd (M := Gv)
            (X := Over.mk (gradedConeProj pres.B))).left = t.snd := by
          have h := congrArg (· ≫ pullback.fst (gradedConeProj pres.B)
            (gradedConeProj pres.B)) t.condition
          simpa only [hΨ₃def, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
            Category.comp_id] using h
        exact pullback.lift (t.fst ≫ pullback.fst (e ≫ s) Gv.hom) (t.fst ≫ γW)
          (by
            apply pullback.hom_ext
            · simp only [Category.assoc, hPsdef, pullback.lift_fst, hPhdef, hsndGC, hγWdef,
                pullback.lift_snd]
            · simp only [Category.assoc, hPsdef, pullback.lift_snd, hPhdef, pullback.lift_snd]
              exact hsnd2.trans hsnd1.symm)
      · intro t
        apply pullback.hom_ext
        · simp [hzedef, hzmapdef]
        · simp only [Category.assoc, hze_snd]
          simp only [← Category.assoc, pullback.lift_snd]
          simp only [Category.assoc, hγWdef, pullback.lift_fst]
      · intro t
        have hsnd2 : t.fst ≫ pullback.fst (e ≫ s) Gv.hom ≫ xb = t.snd := by
          have h := congrArg (· ≫ pullback.snd (gradedConeProj pres.B)
            (gradedConeProj pres.B)) t.condition
          simpa only [hΨ₃def, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
            Category.comp_id] using h
        exact ((Category.assoc _ _ xb).symm.trans
          (congrArg (· ≫ xb) (pullback.lift_fst (t.fst ≫ pullback.fst (e ≫ s) Gv.hom)
            (t.fst ≫ γW) _))).trans hsnd2
      · intro t m hm1 _
        have hfstZ : m ≫ pullback.fst Ps Ph = t.fst ≫ pullback.fst (e ≫ s) Gv.hom := by
          rw [← hzmapdef, ← hze_fst, ← Category.assoc, hm1]
        have hγ : m ≫ pullback.snd Ps Ph = t.fst ≫ γW := by
          apply pullback.hom_ext
          · show (m ≫ pullback.snd Ps Ph) ≫ pullback.fst Gv.hom (gradedConeProj pres.B) =
              (t.fst ≫ γW) ≫ pullback.fst Gv.hom (gradedConeProj pres.B)
            rw [Category.assoc, Category.assoc, ← hze_snd,
              ← Category.assoc m ze (pullback.snd (e ≫ s) Gv.hom), hm1, hγWdef,
              pullback.lift_fst]
          · have h1 : m ≫ pullback.snd Ps Ph ≫ pullback.snd Gv.hom
                (gradedConeProj pres.B) = m ≫ pullback.fst Ps Ph ≫ xa := by
              simp only [Category.assoc, ← hsndGC, hc1]
            calc m ≫ pullback.snd Ps Ph ≫ pullback.snd Gv.hom (gradedConeProj pres.B)
                = m ≫ pullback.fst Ps Ph ≫ xa := h1
              _ = t.fst ≫ pullback.fst (e ≫ s) Gv.hom ≫ xa := by
                  have h2 := congrArg (· ≫ xa) hfstZ
                  simp only [Category.assoc] at h2
                  exact h2
              _ = t.fst ≫ γW ≫ pullback.snd Gv.hom (gradedConeProj pres.B) := by
                  have h2 : γW ≫ pullback.snd Gv.hom (gradedConeProj pres.B) =
                      pullback.fst (e ≫ s) Gv.hom ≫ xa := by
                    rw [hγWdef, pullback.lift_snd]
                  exact congrArg (t.fst ≫ ·) h2.symm
        apply pullback.hom_ext
        · rw [hfstZ, pullback.lift_fst]
        · rw [hγ, pullback.lift_snd]
    haveI : IsSeparated (gradedConeProj pres.B) := hprojSep
    have hdiag : AlgebraicGeometry.IsClosedImmersion
        (pullback.diagonal (gradedConeProj pres.B)) := inferInstance
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hdiag
  have hzmap_eq : zmap = ze ≫ pullback.fst (e ≫ s) Gv.hom := by
    rw [hzmapdef, hzedef, pullback.lift_fst]
  have hzSep : IsSeparated zmap := by
    rw [hzmap_eq]
    haveI : IsSeparated (pullback.fst (e ≫ s) Gv.hom) := by infer_instance
    infer_instance
  have hzQC : QuasiCompact zmap := by
    rw [hzmap_eq]
    haveI : QuasiCompact (pullback.fst (e ≫ s) Gv.hom) := by infer_instance
    infer_instance
  have hzLFT : LocallyOfFiniteType zmap := by
    rw [hzmap_eq]
    haveI : Smooth Gv.hom := hGSmooth
    haveI : LocallyOfFiniteType (pullback.fst (e ≫ s) Gv.hom) := by infer_instance
    infer_instance
  -- Transfer of the three properties along an isomorphism of presheaves over `h_Q`.
  -- The pulled-back pointwise isomorphism presheaf is the scheme `Z`.
  have hisoRa : ∀ {V : Scheme.{0}} (f : V ⟶ πb.U),
      (pres.π_pullback.app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ xa)) ≅
        (aa.app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ e)) := by
    intro V f
    set pa_pt : Ra.space.obj (op V) := πa.a.app (op V) (f ≫ e₂) with hpa_pt
    have hfst : (Ra.objOf pa_pt).fst = schemePt (f ≫ xa) := by
      rw [Ra.objOf_fst]
      congr 1
      have hcomp : Ra.toSource.app (op V) pa_pt =
          (πa.a ≫ Ra.toSource).app (op V) (f ≫ e₂) := rfl
      rw [hcomp]
      have hmap : πa.a ≫ Ra.toSource = yoneda.map xa₁ := by
        rw [hxa₁def, yoneda.map_preimage]
      rw [hmap]
      show (f ≫ e₂) ≫ xa₁ = f ≫ xa
      simp only [Category.assoc, hxadef]
    have hsnd : (Ra.objOf pa_pt).snd = schemePt (f ≫ e) := by
      rw [Ra.objOf_snd]
      congr 1
      have hcomp : Ra.toBase.app (op V) pa_pt =
          (πa.a ≫ Ra.toBase).app (op V) (f ≫ e₂) := rfl
      rw [hcomp]
      have hmap : πa.a ≫ Ra.toBase = yoneda.map e₁ := by
        rw [he₁def, yoneda.map_preimage]
      rw [hmap]
      show (f ≫ e₂) ≫ e₁ = f ≫ e
      simp only [Category.assoc, hedef]
    rw [← hfst, ← hsnd]
    exact (Ra.objOf pa_pt).iso
  have hisoRb' : ∀ {V : Scheme.{0}} (f : V ⟶ πb.U),
      (pres.π_pullback.app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ xb)) ≅
        (bb.app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ e)) := by
    intro V f
    set pb_pt : Rb.space.obj (op V) := πb.a.app (op V) f with hpb_pt
    have hfst : (Rb.objOf pb_pt).fst = schemePt (f ≫ xb) := by
      rw [Rb.objOf_fst]
      congr 1
      have hcomp : Rb.toSource.app (op V) pb_pt =
          (πb.a ≫ Rb.toSource).app (op V) f := rfl
      rw [hcomp]
      have hmap : πb.a ≫ Rb.toSource = yoneda.map xb := by
        rw [hxbdef, yoneda.map_preimage]
      rw [hmap]
      show f ≫ xb = f ≫ xb
      rfl
    have hsnd : (Rb.objOf pb_pt).snd = schemePt (f ≫ e₂) := by
      rw [Rb.objOf_snd]
      congr 1
      have hcomp : Rb.toBase.app (op V) pb_pt =
          (πb.a ≫ Rb.toBase).app (op V) f := rfl
      rw [hcomp]
      have hmap : πb.a ≫ Rb.toBase = yoneda.map e₂ := by
        rw [he₂def, yoneda.map_preimage]
      rw [hmap]
      show f ≫ e₂ = f ≫ e₂
      rfl
    have iso_b := (Rb.objOf pb_pt).iso
    rw [hfst, hsnd] at iso_b
    have hvcomp : (((HodgeAtoms.schemeStackMap e₁).vcomp bb).app ⟨op V⟩).toFunctor.obj
        (schemePt (f ≫ e₂)) =
        (bb.app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ e)) := by
      show (bb.app ⟨op V⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap e₁).app ⟨op V⟩).toFunctor.obj (schemePt (f ≫ e₂))) = _
      rw [hpt_smap]
      simp only [Category.assoc, hedef]
    rw [hvcomp] at iso_b
    exact iso_b
  obtain ⟨e_snd⟩ := pres.π_pullback_snd
  set ξπ : (TauCeti.Stack.twoFiberProduct cone.p u).obj ⟨op C₁⟩ :=
    (pres.π_pullback.app ⟨op C₁⟩).toFunctor.obj ⟨⟨𝟙 C₁⟩⟩ with hξdef
  have hsnd_eq : ∀ {V : Scheme.{0}} (w : V ⟶ C₁),
      (((TauCeti.Stack.twoFiberProduct cone.p u).map w.op.toLoc).toFunctor.obj ξπ).snd =
        schemePt (w ≫ gradedConeProj pres.B) := by
    intro V w
    have hξsnd : ξπ.snd = schemePt (gradedConeProj pres.B) := by
      have h2 := eq_of_hom_schemeFibre
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_snd ⟨op C₁⟩)).app
          ⟨⟨𝟙 C₁⟩⟩).hom
      have h3 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map (gradedConeProj pres.B))).app ⟨op C₁⟩).toFunctor.obj
          ⟨⟨𝟙 C₁⟩⟩ = schemePt (gradedConeProj pres.B) := by
        have h4 := hpt_ofP (𝟙 C₁) (gradedConeProj pres.B)
        rw [show @schemePt C₁ (op C₁) (𝟙 C₁) = (⟨⟨𝟙 C₁⟩⟩ :
            (schemeStack C₁).toSchPseudofunctor.obj ⟨op C₁⟩) from by
          rw [schemePt_eq_mk]] at h4
        rw [h4]
        congr 1
      exact h2.trans h3
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd', hξsnd]
    exact schemePt_map w.op (gradedConeProj pres.B)
  have hnat : ∀ {V : Scheme.{0}} (x : V ⟶ C₁),
      (pres.π_pullback.app ⟨op V⟩).toFunctor.obj (schemePt x) ≅
        ((TauCeti.Stack.twoFiberProduct cone.p u).map x.op.toLoc).toFunctor.obj ξπ := by
    intro V x
    have hmapobj : ((schemeStack C₁).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
        ⟨⟨𝟙 C₁⟩⟩ = schemePt x := by
      rw [schemePt_eq_mk]
      apply ULift.ext
      apply Discrete.ext
      exact Category.id_comp x
    exact (eqToIso (congrArg (pres.π_pullback.app ⟨op V⟩).toFunctor.obj hmapobj)).symm ≪≫
      (Cat.Hom.toNatIso (pres.π_pullback.naturality x.op.toLoc)).app ⟨⟨𝟙 C₁⟩⟩
  have hW : xa ≫ gradedConeProj pres.B = xb ≫ gradedConeProj pres.B := hxaU.trans hxbU.symm
  have hH : (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left ≫
        gradedConeProj pres.B =
      (AddModObj.vadd (M := Gv) (X := Over.mk (gradedConeProj pres.B))).left ≫
        gradedConeProj pres.B :=
    (Over.w (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B)))).trans
      (Over.w (AddModObj.vadd (M := Gv) (X := Over.mk (gradedConeProj pres.B)))).symm
  have hisoRa' : ∀ {V : Scheme.{0}} (f : V ⟶ πb.U),
      (pres.π_pullback.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (f ≫ xa)) ≅
        (aa.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (f ≫ e)) := by
    intro V f
    exact (eqToIso (congrArg (pres.π_pullback.app ⟨op V⟩).toFunctor.obj
        (hseq (f ≫ xa)))).symm ≪≫
      hisoRa f ≪≫ eqToIso (congrArg (aa.app ⟨op V⟩).toFunctor.obj (hseq (f ≫ e)))
  have hisoRb'' : ∀ {V : Scheme.{0}} (f : V ⟶ πb.U),
      (pres.π_pullback.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (f ≫ xb)) ≅
        (bb.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (f ≫ e)) := by
    intro V f
    exact (eqToIso (congrArg (pres.π_pullback.app ⟨op V⟩).toFunctor.obj
        (hseq (f ≫ xb)))).symm ≪≫
      hisoRb' f ≪≫ eqToIso (congrArg (bb.app ⟨op V⟩).toFunctor.obj (hseq (f ≫ e)))
  have ia : (aa.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj e) ≅
      (pres.π_pullback.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj xa) :=
    eqToIso (congrArg (fun q => (aa.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj q))
        (Category.id_comp e).symm) ≪≫ (hisoRa' (𝟙 πb.U)).symm ≪≫
      (eqToIso (congrArg
        (fun q => (pres.π_pullback.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj q))
        (Category.id_comp xa).symm)).symm
  have ib : (bb.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj e) ≅
      (pres.π_pullback.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj xb) :=
    eqToIso (congrArg (fun q => (bb.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj q))
        (Category.id_comp e).symm) ≪≫ (hisoRb'' (𝟙 πb.U)).symm ≪≫
      (eqToIso (congrArg
        (fun q => (pres.π_pullback.app (.mk (op πb.U))).toFunctor.obj (StacksBridge.mapObj q))
        (Category.id_comp xb).symm)).symm
  obtain ⟨hisoPB, hbasePB⟩ := isom_action_square_iso
    (X := TauCeti.Stack.twoFiberProduct cone.p u)
    (C1 := (Over.mk (gradedConeProj pres.B)).left)
    (H := (MonoidalCategory.tensorObj Gv (Over.mk (gradedConeProj pres.B))).left)
    (Q := Q) (W := πb.U) (B2 := U) (ξ := ξπ)
    (pr := (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left)
    (act := (AddModObj.vadd (M := Gv) (X := Over.mk (gradedConeProj pres.B))).left)
    (xa := xa) (xb := xb) (e := e) (p1 := gradedConeProj pres.B) (p2 := gradedConeProj pres.B)
    (aa := aa) (bb := bb) (hW := hW) (hH := hH)
    (txa := pres.π_pullback)
    (hξ := by rw [hξdef, StacksBridge.mapObj_eq]; congr 1 <;> rfl) (α := _)
    (hbij := hαbij) (ia := ia) (ib := ib)
  have hPBsep : IsSeparatedHom
      (pullback.snd (StacksBridge.isomPointwiseToBase aa bb) (yoneda.map e)) :=
    isSeparatedHom_of_iso hisoPB hbasePB (by
    show MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0}
      (pullback.diagonal ((_root_.CategoryTheory.yoneda).map zmap))
    have hdiag : AlgebraicGeometry.IsClosedImmersion (pullback.diagonal zmap) := by
      haveI := hzSep
      infer_instance
    have h1 : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0}
        ((CategoryTheory.yoneda).map (pullback.diagonal zmap)) :=
      MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion.{0})
        (F := CategoryTheory.yoneda) hdiag
    set h2 : pullback ((_root_.CategoryTheory.yoneda).map zmap)
        ((_root_.CategoryTheory.yoneda).map zmap) ≅
        (_root_.CategoryTheory.yoneda).obj (pullback zmap zmap) :=
      ((IsPullback.of_hasPullback zmap zmap).map _root_.CategoryTheory.yoneda).isoPullback.symm
      with hh2def
    exact (MorphismProperty.arrow_mk_iso_iff
      (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0})
      (Arrow.isoMk
        (f := Arrow.mk (pullback.diagonal ((_root_.CategoryTheory.yoneda).map zmap)))
        (g := Arrow.mk ((_root_.CategoryTheory.yoneda).map (pullback.diagonal zmap)))
        (l := Iso.refl _) (r := h2) (h := by
          have hdiagiso : ((_root_.CategoryTheory.yoneda).map (pullback.diagonal zmap)) ≫
                h2.inv =
              pullback.diagonal ((_root_.CategoryTheory.yoneda).map zmap) := by
            apply pullback.hom_ext <;> simp [pullback.diagonal, hh2def, ← Functor.map_comp]
          simp only [Iso.refl_hom, Category.id_comp]
          rw [← hdiagiso]
          simp [Category.assoc]))).mpr h1)
  have hPBqc : IsQuasiCompactHom
      (pullback.snd (StacksBridge.isomPointwiseToBase aa bb) (yoneda.map e)) :=
    isQuasiCompactHom_of_iso hisoPB hbasePB (by
    rw [isQuasiCompactHom_iff]
    intro V _hV s'
    have hpbIso : pullback ((_root_.CategoryTheory.yoneda).map zmap)
        ((_root_.CategoryTheory.yoneda).map s') ≅
        (_root_.CategoryTheory.yoneda).obj (pullback zmap s') :=
      ((IsPullback.of_hasPullback zmap s').map _root_.CategoryTheory.yoneda).isoPullback.symm
    haveI : QuasiCompact (pullback.snd zmap s') :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback zmap s') hzQC
    haveI : CompactSpace ↥(pullback zmap s') := by infer_instance
    have hcomp : CompactSpace (Points (yoneda.obj (pullback zmap s'))) := by
      obtain ⟨e1, -⟩ := points_space_agreement_homeomorph
        (AlgSpace.ofScheme.obj (pullback zmap s'))
      obtain ⟨e2, -, -⟩ := closedInclusion_schemeHomeo (pullback zmap s')
      letI := dmFiniteTypeProperStacks.pointsTopology
        (ofAlgSpace (AlgSpace.ofScheme.obj (pullback zmap s')))
      exact @Homeomorph.compactSpace _ _ _ _ inferInstance (e2.trans e1.symm)
    exact @Homeomorph.compactSpace _ _ _ _ hcomp
      (pointsMap_isHomeomorph hpbIso.hom).homeomorph.symm)
  have hzLFT' : LocallyOfFiniteType
      (pullback.fst (pullback.lift xa xb hW)
        (pullback.lift (CartesianMonoidalCategory.snd Gv (Over.mk (gradedConeProj pres.B))).left
          (AddModObj.vadd (M := Gv) (X := Over.mk (gradedConeProj pres.B))).left hH)) := hzLFT
  have hPBlft : HoldsViaSome @LocallyOfFiniteType
      (pullback.snd (StacksBridge.isomPointwiseToBase aa bb) (yoneda.map e)) :=
    holdsViaSome_lft_of_iso hisoPB hbasePB
      ⟨⟨Z, 𝟙 _, EtaleAtlas.of_isIso _⟩, by simpa using hzLFT'⟩
  -- Descent along `e`.
  have hPWalg : IsAlgebraicSpace (StacksBridge.isomPointwise aa bb) := halg
  have hPWdiag : RepresentableDiagonal (StacksBridge.isomPointwise aa bb) :=
    hPWalg.representableDiagonal
  have hsepPW : IsSeparatedHom (StacksBridge.isomPointwiseToBase aa bb) :=
    isSeparatedHom_of_pullback_snd_smooth_surjective hPWdiag e hesurj hPBsep
  have hqcPW : IsQuasiCompactHom (StacksBridge.isomPointwiseToBase aa bb) :=
    isQuasiCompactHom_of_pullback_snd_smooth_surjective e hesurj hPBqc
  have hlftPW : HoldsViaSome @LocallyOfFiniteType
      (StacksBridge.isomPointwiseToBase aa bb) :=
    holdsViaSome_lft_of_pullback_snd_smooth_surjective hPWalg e hPBlft
  exact ⟨hsepPW, hqcPW, hlftPW⟩

end HodgeAtoms.Stack
