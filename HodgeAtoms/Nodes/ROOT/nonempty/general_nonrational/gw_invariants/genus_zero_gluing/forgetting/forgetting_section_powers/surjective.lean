module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.off_bubble
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.strict_section
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Every point away from the contracted marking lifts to the enlarged family. -/
theorem tautologicalCurve_surjective (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
      (u : C) (η : N) (_φ : u.fst ≅ q.obj η) (i : Fin n)
      (hr : r η ≫ (q.obj η).obj.of.obj.curve.toBase = η.obj.of.obj.curve.toBase),
      IsForgottenMarkFiberContraction η.obj.of.obj (q.obj η).obj.of.obj 0 (r η) hr →
      η.obj.of.obj.curve.marking 0 ≫ r η = (q.obj η).obj.of.obj.curve.marking i →
      (∀ t : T.left, w u t ∉ Set.range (u.fst.obj.of.obj.curve.marking i)) →
      ∃ x : D, x.fst = η ∧ Nonempty (R.obj x ⟶ u) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N C D z w q r R θ hθ u η φ i hr hf hm ho
  let l := φ.hom.down.hom.iso.hom.hom.curve
  have : IsIso l.hom := inferInstanceAs (IsIso φ.hom.down.hom.iso.hom.hom.curve.hom)
  have avoid : ∀ t : T.left, (w u ≫ l.hom) t ∉ Set.range ((q.obj η).obj.of.obj.curve.marking i) := by
    rintro t ⟨p,hp⟩
    apply ho t
    refine ⟨p,l.hom.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun k => k p) (l.marking_comp_hom i)).trans hp
  obtain ⟨s,hs,-⟩ := existsUnique_lift_off_forgotten_mark hf η.obj.of.property
    (q.obj η).obj.of.property hm (w u ≫ l.hom) avoid
  have sec : s ≫ η.obj.of.obj.curve.toBase = 𝟙 _ := by
    erw [← hr, ← Category.assoc, hs, Category.assoc, l.hom_comp_toBase]
    exact section_comp_toBase Y n β T u
  obtain ⟨x, rfl, hx⟩ := exists_obj_of_section_eq Y (n+1) β T η s sec
  change z x ≫ 𝟙 _ = s at hx
  rw [Category.comp_id] at hx
  refine ⟨x, rfl, ?_⟩
  let a : (R.obj x).fst ⟶ u.fst := θ.hom.app x ≫ φ.inv
  have ha : a ≫ φ.hom = θ.hom.app x := by unfold a; erw [Category.assoc, φ.inv_hom_id, Category.comp_id]
  obtain ⟨b,-⟩ := exists_hom_of_section Y n β T a (by
    apply (cancel_mono l.hom).mp
    have he : a.down.hom.iso.hom.hom.curve.hom ≫ l.hom =
        (θ.hom.app x).down.hom.iso.hom.hom.curve.hom :=
      congrArg (fun k => k.down.hom.iso.hom.hom.curve.hom) ha
    erw [Category.assoc, he]
    exact (hθ x).trans (by rw [hx]; exact hs))
  exact ⟨b⟩

end HodgeAtoms.Stack
