module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- In the two stable-family coordinates, the contraction of the inserted curve
is the Yoneda image of the selected stabilization map. -/
theorem forgettingContractionCoordinates
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let st := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (θ : st.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} st.1)
      (p : N ⟶ prestableCurveStack (n+1) S)
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β)
      (T : Over S) (η : N.obj ⟨op T⟩),
      let y := (st.2.2.1.app ⟨op T⟩).toFunctor.obj η
      let l := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
      let m := ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso.hom.1.left.hom
      let F := η.obj.of.obj.curve
      let G := ((st.1.app ⟨op T⟩).toFunctor.obj η).obj.of.obj.curve
      ∀ (X : Family (n+1) T.left) (e : (p.app ⟨op T⟩).toFunctor.obj η ≅ X)
        (r : (familyOf X).space ⟶ (familyOf y.snd.obj).space),
        (familyHom e.hom).left.hom ≫ r.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map l = m ≫ yoneda.map (st.2.2.2 T η) →
        ∃ (j₁ : (familyOf X).space.left.obj ≅ yoneda.obj F.total)
          (j₀ : (familyOf y.snd.obj).space.left.obj ≅ yoneda.obj G.total),
          j₁.hom ≫ yoneda.map F.toBase = (familyOf X).space.hom.hom ∧
          j₀.hom ≫ yoneda.map G.toBase = (familyOf y.snd.obj).space.hom.hom ∧
          r.left.hom ≫ j₀.hom = j₁.hom ≫ yoneda.map (st.2.2.2 T η) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S N st θ p mp T η y l m F G X e r he
  let spaceIso {k : ℕ} {A B : MarkedCurveFamily T.left k} (a : A ≅ B) :
      A.space.left.obj ≅ B.space.left.obj :=
    ⟨a.hom.1.left.hom, a.inv.1.left.hom,
      by rw [← MarkedCurveFamily.comp_left_hom, a.hom_inv_id, MarkedCurveFamily.id_left_hom],
      by rw [← MarkedCurveFamily.comp_left_hom, a.inv_hom_id, MarkedCurveFamily.id_left_hom]⟩
  let j : (familyOf X).space.left.obj ≅ yoneda.obj F.total :=
    ⟨(familyHom e.inv).left.hom, (familyHom e.hom).left.hom,
      by rw [← familyHom_comp_left_hom, e.inv_hom_id, familyHom_id_left_hom_aux],
      by rw [← familyHom_comp_left_hom, e.hom_inv_id, familyHom_id_left_hom_aux]; rfl⟩ ≪≫
      spaceIso ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso
  let a : familyOf y.snd.obj ≅ MarkedCurveFamily.ofPointed G :=
    y.iso.inv.hom.iso ≪≫ (((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor.map
      ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η)).hom.iso
  refine ⟨j, spaceIso a, ?_, congrArg InducedCategory.Hom.hom a.hom.1.w, ?_⟩
  · change ((familyHom e.inv).left.hom ≫ m) ≫ _ = _
    have hm : m ≫ yoneda.map F.toBase =
        (familyOf ((p.app ⟨op T⟩).toFunctor.obj η)).space.hom.hom :=
      congrArg InducedCategory.Hom.hom ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso.hom.1.w
    erw [Category.assoc, hm]
    exact congrArg InducedCategory.Hom.hom (familyHom e.inv).w
  · have hi : (familyHom e.inv).left.hom ≫ (familyHom e.hom).left.hom = 𝟙 _ := by
      rw [← familyHom_comp_left_hom, e.inv_hom_id, familyHom_id_left_hom_aux]
    change r.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l =
      ((familyHom e.inv).left.hom ≫ m) ≫ _
    erw [Category.assoc, ← he, ← Category.assoc (familyHom e.inv).left.hom, hi, Category.id_comp]

end HodgeAtoms.Stack
