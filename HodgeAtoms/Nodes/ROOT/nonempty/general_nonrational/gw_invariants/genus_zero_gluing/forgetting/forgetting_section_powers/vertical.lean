module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.off_bubble
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A vertical arrow between contracted points avoiding the old mark
lifts over the identity, because contraction is injective there. -/
theorem tautologicalCurve_vertical (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
      (x y : D) (h : x.fst = y.fst) (u v : C) (b : u ⟶ v)
      (φ : u.fst ⟶ q.obj x.fst) (ψ : v.fst ⟶ q.obj y.fst)
      (i : Fin n) (hr : r x.fst ≫ (q.obj x.fst).obj.of.obj.curve.toBase =
        x.fst.obj.of.obj.curve.toBase),
      IsForgottenMarkFiberContraction x.fst.obj.of.obj (q.obj x.fst).obj.of.obj 0 (r x.fst) hr →
      x.fst.obj.of.obj.curve.marking 0 ≫ r x.fst = (q.obj x.fst).obj.of.obj.curve.marking i →
      (∀ t : T.left, w u t ∉ Set.range (u.fst.obj.of.obj.curve.marking i)) →
      b.fst ≫ ψ = φ ≫ q.map (eqToHom h) →
      w u ≫ φ.down.hom.iso.hom.hom.curve.hom = z x ≫ r x.fst →
      w v ≫ ψ.down.hom.iso.hom.hom.curve.hom = z y ≫ r y.fst →
      ∃ a : x ⟶ y, a.fst = eqToHom h := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N C D z w q r x y h u v b φ ψ i hr hf hm ho hb hx hy
  apply exists_hom_of_section Y (n+1) β T
  have aux (a d : N) (h : a = d)
      (s : T.left ⟶ a.obj.of.obj.curve.total) (t : T.left ⟶ d.obj.of.obj.curve.total)
      (φ : u.fst ⟶ q.obj a) (ψ : v.fst ⟶ q.obj d)
      (hr : r a ≫ (q.obj a).obj.of.obj.curve.toBase = a.obj.of.obj.curve.toBase)
      (hf : IsForgottenMarkFiberContraction a.obj.of.obj (q.obj a).obj.of.obj 0 (r a) hr)
      (hm : a.obj.of.obj.curve.marking 0 ≫ r a = (q.obj a).obj.of.obj.curve.marking i)
      (hb : b.fst ≫ ψ = φ ≫ q.map (eqToHom h))
      (hx : w u ≫ φ.down.hom.iso.hom.hom.curve.hom = s ≫ r a)
      (hy : w v ≫ ψ.down.hom.iso.hom.hom.curve.hom = t ≫ r d) :
      s ≫ (eqToHom h).down.hom.iso.hom.hom.curve.hom = t := by
    subst d
    rw [eqToHom_refl,q.map_id,Category.comp_id] at hb
    let l := φ.down.hom.iso.hom.hom.curve
    have : IsIso l.hom := inferInstanceAs (IsIso φ.down.hom.iso.hom.hom.curve.hom)
    have avoid : ∀ t : T.left, (w u ≫ l.hom) t ∉ Set.range ((q.obj a).obj.of.obj.curve.marking i) := by
      rintro t ⟨p,hp⟩
      apply ho t
      refine ⟨p,l.hom.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun k => k p) (l.marking_comp_hom i)).trans hp
    have ht : w u ≫ l.hom = t ≫ r a := by
      have he : l.hom = b.fst.down.hom.iso.hom.hom.curve.hom ≫
          ψ.down.hom.iso.hom.hom.curve.hom :=
        congrArg (fun k => k.down.hom.iso.hom.hom.curve.hom) hb.symm
      have hw : w u ≫ b.fst.down.hom.iso.hom.hom.curve.hom = w v := section_comp_hom Y n β T b
      rw [he]
      exact (Category.assoc (w u) b.fst.down.hom.iso.hom.hom.curve.hom
        ψ.down.hom.iso.hom.hom.curve.hom).symm.trans
        ((congrArg (· ≫ ψ.down.hom.iso.hom.hom.curve.hom) hw).trans hy)
    have huniq := existsUnique_lift_off_forgotten_mark hf a.obj.of.property
      (q.obj a).obj.of.property hm (w u ≫ l.hom) avoid
    change s ≫ 𝟙 _ = t
    rw [Category.comp_id]
    exact huniq.unique hx.symm ht.symm
  exact aux x.fst y.fst h (z x) (z y) φ ψ hr hf hm hb hx hy

end HodgeAtoms.Stack
