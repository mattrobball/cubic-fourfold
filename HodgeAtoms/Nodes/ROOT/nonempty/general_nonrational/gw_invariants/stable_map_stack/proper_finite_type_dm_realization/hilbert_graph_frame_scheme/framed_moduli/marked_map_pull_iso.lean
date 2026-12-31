module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

universe u

/-- A marked map whose curve is cartesian over that of `x`, with the same markings and the same map
to the target, is isomorphic to the pullback of `x`, by the induced isomorphism of curves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_map_pull_iso"]
theorem exists_markedMapPull_iso {B Y : Scheme.{u}} (sY : Y ⟶ B) (n : ℕ) {S T : Over B} (a : S ⟶ T)
    (x : MarkedMapObject sY T.hom n) (v : MarkedMapObject sY S.hom n)
    (m : v.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (h_pb : IsPullback m v.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ x.of.obj.curve.marking i)
    (h_f : m ≫ x.of.obj.map ≫ pullback.fst sY T.hom = v.of.obj.map ≫ pullback.fst sY S.hom) :
    ∃ e : (markedMapPull sY n a).obj x ≅ v,
      e.inv.iso.hom.hom.curve.hom ≫ pullback.fst x.of.obj.curve.toBase a.left = m ∧
      e.inv.iso.hom.hom.curve.hom ≫ pullback.snd x.of.obj.curve.toBase a.left =
        v.of.obj.curve.toBase := by
  let w := (markedMapPull sY n a).obj x
  let c : v.of.obj.curve.total ≅ w.of.obj.curve.total := h_pb.isoPullback
  have hc₁ : c.hom ≫ pullback.fst x.of.obj.curve.toBase a.left = m := h_pb.isoPullback_hom_fst
  have hc₂ : c.hom ≫ pullback.snd x.of.obj.curve.toBase a.left = v.of.obj.curve.toBase :=
    h_pb.isoPullback_hom_snd
  have hwm : w.of.obj.map ≫ pullback.fst sY S.hom =
      pullback.fst x.of.obj.curve.toBase a.left ≫ x.of.obj.map ≫ pullback.fst sY T.hom :=
    markedMapPull_map_fst sY n a x
  have hmark : ∀ i, v.of.obj.curve.marking i ≫ c.hom = w.of.obj.curve.marking i := by
    intro i
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (v.of.obj.curve.marking i ≫ ·) hc₁).trans
        ((h_mark i).trans ?_))
      exact (PointedPrestableFamily.pullback_marking_fst x.of.obj.curve a.left i).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (v.of.obj.curve.marking i ≫ ·) hc₂).trans
        ((v.of.obj.curve.marking_comp_toBase i).trans ?_))
      exact (PointedPrestableFamily.pullback_marking_snd x.of.obj.curve a.left i).symm
  have hmap : c.hom ≫ w.of.obj.map = v.of.obj.map := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) hwm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ x.of.obj.map ≫ pullback.fst sY T.hom) hc₁).trans h_f)))
    · rw [Category.assoc, w.of.obj.w, v.of.obj.w]
      exact hc₂
  let e₁ : v.of.obj.curve ≅ w.of.obj.curve := PointedPrestableFamily.isoMk c hc₂ hmark
  let e₂ : v.of.obj ≅ w.of.obj := PrestableMap.isoMk e₁
    ((congrArg (· ≫ w.of.obj.map) (PointedPrestableFamily.isoMk_hom_hom c hc₂ hmark)).trans hmap)
  let e₃ : v ≅ w := Core.isoMk (ObjectProperty.isoMk _ e₂)
  have he : e₃.symm.inv.iso.hom.hom.curve.hom = c.hom := by
    have h₁ : e₃.symm.inv.iso.hom.hom.curve.hom = e₁.hom.hom := by simp [e₃, e₂]
    exact h₁.trans (PointedPrestableFamily.isoMk_hom_hom c hc₂ hmark)
  refine ⟨e₃.symm, ?_, ?_⟩
  · rw [he]
    exact hc₁
  · rw [he]
    exact hc₂

end HodgeAtoms.HilbertGraph
