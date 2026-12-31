module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.lift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.representing_space_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.base_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_space_section_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false in
/-- On a test scheme, identify the object of the universal curve with the
pullback of the family equipped with the section giving the specified point. -/
@[blueprint "HodgeAtoms.Stack.insertion_section_model"]
theorem insertion_section_model {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC)
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h') :
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let tCurve : (schemeStack T').toSchPseudofunctor ⟶ markedCurveStack n := h' ≫ bCurve
    let X₀ : MarkedCurveSections.Family n T' := (tCurve.app ⟨op T'⟩).toFunctor.obj idT'
    let Ccurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf X₀
    ∃ eR : R'.space ≅ Ccurve.space.left.obj,
      eR.hom ≫ Ccurve.space.hom.hom = R'.toBase ∧
      ∀ (W : Scheme.{0}) (z : R'.space.obj (op W))
        (v : W ⟶ T') (k : W ⟶ S),
        k = v ≫ SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT') →
        ∀ (a : yoneda.obj W ⟶ (Ccurve.pullback v).space.left.obj),
          a ≫ pullback.fst Ccurve.space.hom.hom (yoneda.map v) = yonedaEquiv.symm (eR.hom.app (op W) z) →
          a ≫ (Ccurve.pullback v).space.hom.hom = 𝟙 _ →
          ∃ x : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩,
            Nonempty (SliceExtension.mk k x ≅ (R'.objOf z).fst) ∧
            ∃ e : Ccurve.pullback v ≅ familyOf x.obj,
              a ≫ e.hom.1.left.hom = x.val.section_.hom := by
  intro idT' tCurve X₀ Ccurve
  obtain ⟨eR,hb,hsec⟩ := stableMapCurveSpaceSectionIso iC iB q bCurve ib iq hC hB h' R'
  refine ⟨eR,hb,?_⟩
  intro W z v k hk a ha ha'
  have hv : R'.toBase.app (op W) z = v := by
    have hw : a ≫ pullback.fst Ccurve.space.hom.hom (yoneda.map v) ≫ Ccurve.space.hom.hom =
        yoneda.map v := by
      have hs : a ≫ pullback.snd Ccurve.space.hom.hom (yoneda.map v) = 𝟙 _ := ha'
      rw [pullback.condition, ← Category.assoc, hs, Category.id_comp]
    rw [← Category.assoc, ha] at hw
    have ht := congrArg yonedaEquiv hw
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at ht
    rw [← hb]
    exact ht.trans (yonedaEquiv_yoneda_map v)
  have hpt := R'.objOf_snd z
  rw [hv] at hpt
  have h_snd : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' =
      ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd := by
    have hidT : idT' = schemePt (𝟙 T') := (schemePt_eq_mk (𝟙 T')).symm
    rw [hidT]
    exact ((schemePt_map v.op (𝟙 T')).trans (congrArg schemePt (Category.comp_id v))).trans hpt.symm
  obtain ⟨k',x,⟨ec⟩⟩ := exists_sliceLift iC hC (R'.objOf z).fst
  have hkk : k' = k := by
    have hq := sliceExtension_g_app iC hC iB hB _ q iq (R'.objOf z).fst
    have h1 := SliceExtension.g_eq_of_hom (R'.objOf z).iso.hom
    rw [hpt, schemePt_eq_mk] at h1
    exact (sliceLift_base iC hC k' x ec).symm.trans (hq.symm.trans
      (h1.trans ((sliceExtension_g_schemePoint h' v).trans hk.symm)))
  subst k'
  refine ⟨x,⟨(eqToIso (Functor.congr_obj (hC.1 (Over.mk k)) x)).symm ≪≫ ec⟩,?_⟩
  let m := fibreCurveComparison q bCurve h' v idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
    (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
    liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
      iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) x
  refine ⟨((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map m).hom.iso,?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  apply hsec W z v hv h_snd k x ec (yonedaEquiv a)
  · rw [← yonedaEquiv_comp, ha, Equiv.apply_symm_apply]
  · have hs : a ≫ pullback.snd Ccurve.space.hom.hom (yoneda.map v) = 𝟙 _ := ha'
    rw [← yonedaEquiv_comp, hs]
    rfl

end HodgeAtoms.Stack
