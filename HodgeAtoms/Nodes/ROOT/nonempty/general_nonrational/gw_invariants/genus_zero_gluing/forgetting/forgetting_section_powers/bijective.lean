module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.off_bubble
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.vertical_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.vertical
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Over families on which forgetting is fully faithful, the induced curve
contraction is fully faithful away from the contracted marking. -/
theorem tautologicalCurve_bijective (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let M := ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩
    let N := ((degreeStableMapProperty Y (n+1) β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩
    let C := (tautologicalCurve Y n β).1.obj ⟨op T⟩
    let D := (tautologicalCurve Y (n+1) β).1.obj ⟨op T⟩
    let z := fun x : D => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
    let w := fun x : C => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
    ∀ (q : N ⥤ M) (r : ∀ a : N, a.obj.of.obj.curve.total ⟶ (q.obj a).obj.of.obj.curve.total)
      (R : D ⥤ C) (θ : R ⋙ ((tautologicalCurve Y n β).2.app ⟨op T⟩).toFunctor ≅
        ((tautologicalCurve Y (n+1) β).2.app ⟨op T⟩).toFunctor ⋙ q)
      (_hθ : ∀ a : D, w (R.obj a) ≫ (θ.hom.app a).down.hom.iso.hom.hom.curve.hom =
        z a ≫ r a.fst)
      (x y : D) (i : Fin n) (hr : r x.fst ≫ (q.obj x.fst).obj.of.obj.curve.toBase =
        x.fst.obj.of.obj.curve.toBase),
      IsForgottenMarkFiberContraction x.fst.obj.of.obj (q.obj x.fst).obj.of.obj 0 (r x.fst) hr →
      x.fst.obj.of.obj.curve.marking 0 ≫ r x.fst = (q.obj x.fst).obj.of.obj.curve.marking i →
      (∀ t : T.left, w (R.obj x) t ∉ Set.range ((R.obj x).fst.obj.of.obj.curve.marking i)) →
      Function.Bijective (fun u : x.fst ⟶ y.fst => q.map u) →
      Function.Bijective (fun a : x ⟶ y => R.map a) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N C D z w q r R θ hθ x y i hr hf hm ho hq
  refine bijective_of_vertical_lifts _ _ R q θ x y
    (fun _ _ => hom_eq_of_fst_eq Y (n+1) β T _ _)
    (fun _ _ => hom_eq_of_fst_eq Y n β T _ _) hq ?_ ?_
  · intro u
    change x.fst ⟶ y.fst at u
    have hu : IsIso u.down.hom := by
      refine ⟨⟨⟨u.down.hom.iso.symm⟩, ?_, ?_⟩⟩
      · apply Core.hom_ext
        exact u.down.hom.iso.hom_inv_id
      · apply Core.hom_ext
        exact u.down.hom.iso.inv_hom_id
    have : IsIso u.down := by
      refine ⟨⟨⟨inv u.down.hom⟩, ?_, ?_⟩⟩
      · exact InducedCategory.hom_ext (IsIso.hom_inv_id u.down.hom)
      · exact InducedCategory.hom_ext (IsIso.inv_hom_id u.down.hom)
    have : IsIso u := by
      refine ⟨⟨⟨inv u.down⟩, ?_, ?_⟩⟩
      · exact congrArg ULift.up (IsIso.hom_inv_id u.down)
      · exact congrArg ULift.up (IsIso.inv_hom_id u.down)
    let F := ((degreeForgetfulMorphism Y (n+1) β).app ⟨op T⟩).toFunctor
    let a : D := ⟨x.fst, y.snd, F.mapIso (asIso u) ≪≫ y.iso⟩
    let e : a ≅ y := Limits.CategoricalPullback.mkIso (asIso u) (Iso.refl _) (by
      rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]; rfl)
    exact ⟨a, rfl, e, Category.id_comp u⟩
  · intro a h b hb
    refine tautologicalCurve_vertical Y n β T q r x a h _ _ b (θ.hom.app x)
      (θ.hom.app a) i hr hf hm ho ?_ (hθ x) (hθ a)
    apply (cancel_epi (θ.inv.app x)).mp
    exact hb.trans (θ.inv_hom_id_app_assoc x _).symm

end HodgeAtoms.Stack
