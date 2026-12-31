module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Pullback preserves a marked one-node gluing over a common base,
with both inclusions lying over the given inclusions. -/
theorem bigJFixed_pull_glued {S Y : Scheme.{0}} {f : Y ⟶ S}
    {U V : Over S} {m n k : ℕ} {a : Fin m} {b : Fin n}
    {e : OneNodeMarks a b ≃ Fin k}
    (P : MarkedMapObject f U.hom m) (Q : MarkedMapObject f U.hom n)
    (F : MarkedMapObject f U.hom k) (v : V ⟶ U) :
    let fam := fun {B : Over S} {j} (M : MarkedMapObject f B.hom j) =>
      (⟨B,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let pull := fun {j} (M : MarkedMapObject f U.hom j) => (markedMapPull f j v).obj M
    let p := fun {j} (M : MarkedMapObject f U.hom j) =>
      pullback.fst M.of.obj.curve.toBase v.left
    ∀ (d : OneNodeGlued a b e (fam (B := U) P) (fam (B := U) Q) (fam (B := U) F)),
    d.baseLeft = Iso.refl U → d.baseRight = Iso.refl U →
    ∃ c : OneNodeGlued a b e (fam (B := V) (pull P)) (fam (B := V) (pull Q))
        (fam (B := V) (pull F)),
      c.baseLeft = Iso.refl V ∧ c.baseRight = Iso.refl V ∧
      c.left ≫ p F = p P ≫ d.left ∧ c.right ≫ p F = p Q ≫ d.right := by
  intro fam pull p d bl br
  let C := F.of.obj.curve
  let D := (pull F).of.obj.curve
  have leg {j} (M : MarkedMapObject f U.hom j) (i : M.of.obj.curve.total ⟶ C.total)
      (hi : i ≫ C.toBase = M.of.obj.curve.toBase)
      (hm : i ≫ F.of.obj.map ≫ pullback.fst f U.hom = M.of.obj.map ≫ pullback.fst f U.hom) :
      ∃ l : (pull M).of.obj.curve.total ⟶ D.total,
        l ≫ p F = p M ≫ i ∧ l ≫ D.toBase = (pull M).of.obj.curve.toBase ∧
        l ≫ (pull F).of.obj.map ≫ pullback.fst f V.hom =
          (pull M).of.obj.map ≫ pullback.fst f V.hom ∧
        ∀ x y, M.of.obj.curve.marking x ≫ i = C.marking y →
          (pull M).of.obj.curve.marking x ≫ l = D.marking y := by
    have h : IsPullback (p F) D.toBase C.toBase v.left :=
      IsPullback.of_hasPullback _ _
    have w : (p M ≫ i) ≫ C.toBase = (pull M).of.obj.curve.toBase ≫ v.left := by
      rw [Category.assoc,hi]
      exact pullback.condition
    let l := h.lift _ _ w
    have hl : l ≫ p F = p M ≫ i := h.lift_fst _ _ _
    have hr : l ≫ D.toBase = (pull M).of.obj.curve.toBase := h.lift_snd _ _ _
    refine ⟨l, hl, hr, ?_, ?_⟩
    · have H (t) (Z : MarkedMapObject f U.hom t) :
          (pull Z).of.obj.map ≫ pullback.fst f V.hom =
            p Z ≫ Z.of.obj.map ≫ pullback.fst f U.hom :=
        HilbertGraph.markedMapPull_map_fst _ _ v Z
      rw [H _ F,H _ M,← Category.assoc,hl,Category.assoc,hm]
    · intro x y hx
      apply h.hom_ext
      · have hfst {t} (Z : MarkedMapObject f U.hom t) (u) :
            (pull Z).of.obj.curve.marking u ≫ p Z = v.left ≫ Z.of.obj.curve.marking u :=
          Z.of.obj.curve.pullback_marking_fst _ _
        rw [Category.assoc,hl,← Category.assoc,hfst,Category.assoc,hx]
        exact (hfst F y).symm
      · rw [Category.assoc,hr,PointedPrestableFamily.marking_comp_toBase,
          PointedPrestableFamily.marking_comp_toBase]
  have il : d.left ≫ C.toBase = P.of.obj.curve.toBase := by
    have h := d.left_base
    rw [bl] at h
    exact h.trans (Category.comp_id _)
  have ir : d.right ≫ C.toBase = Q.of.obj.curve.toBase := by
    have h := d.right_base
    rw [br] at h
    exact h.trans (Category.comp_id _)
  obtain ⟨l,lf,ls,lm,lk⟩ := leg P d.left il d.left_map
  obtain ⟨r,rf,rs,rm,rk⟩ := leg Q d.right ir d.right_map
  refine ⟨⟨Iso.refl V,Iso.refl V,l,r,?_,ls.trans (Category.comp_id _).symm,
    rs.trans (Category.comp_id _).symm,lm,rm,?_,?_⟩,rfl,rfl,lf,rf⟩
  · let s := P.of.obj.curve.marking a
    let t := Q.of.obj.curve.marking b
    have po : IsPushout s t d.left d.right := by
      have h := d.isPushout
      rw [bl,br] at h
      change IsPushout (𝟙 _ ≫ s) (𝟙 _ ≫ t) _ _ at h
      rwa [Category.id_comp,Category.id_comp] at h
    have cs : IsClosedImmersion s :=
      s.isClosedImmersion_of_comp_eq_id (P.of.obj.curve.marking_comp_toBase _)
    have ct : IsClosedImmersion t :=
      t.isClosedImmersion_of_comp_eq_id (Q.of.obj.curve.marking_comp_toBase _)
    obtain ⟨cl,cr,_⟩ := pushoutBasic_A4 («S» := S) po
    change IsPushout (𝟙 _ ≫ (pull P).of.obj.curve.marking a)
      (𝟙 _ ≫ (pull Q).of.obj.curve.marking b) l r
    rw [Category.id_comp,Category.id_comp]
    have hp : IsPullback (p P) (pull P).of.obj.curve.toBase (d.left ≫ C.toBase) v.left := by
      rw [il]
      exact IsPullback.of_hasPullback _ _
    have hq : IsPullback (p Q) (pull Q).of.obj.curve.toBase (d.right ≫ C.toBase) v.left := by
      rw [ir]
      exact IsPullback.of_hasPullback _ _
    exact isPushout_sections_baseChange po C.toBase v.left
      (by rw [il]; exact P.of.obj.curve.marking_comp_toBase _) hp hq
      (IsPullback.of_hasPullback _ _) (P.of.obj.curve.pullback_marking_fst _ _)
      ((pull P).of.obj.curve.marking_comp_toBase _) (Q.of.obj.curve.pullback_marking_fst _ _)
      ((pull Q).of.obj.curve.marking_comp_toBase _) lf ls rf rs
  · intro x
    have h := d.left_mark x
    rw [bl] at h
    exact (lk _ _ (h.trans (Category.id_comp _))).trans (Category.id_comp _).symm
  · intro x
    have h := d.right_mark x
    rw [br] at h
    exact (rk _ _ (h.trans (Category.id_comp _))).trans (Category.id_comp _).symm
end HodgeAtoms
