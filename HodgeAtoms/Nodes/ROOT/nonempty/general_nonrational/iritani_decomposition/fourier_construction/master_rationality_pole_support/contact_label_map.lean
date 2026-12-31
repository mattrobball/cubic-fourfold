module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits
theorem contact_label_map {S : Scheme.{0}} {Y U V : Over S} {n : ℕ}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction Y.hom G)
    (a : V ⟶ U) (g : G.obj (op V))
    (z : MarkedMapObject Y.hom U.hom n) (w : MarkedMapObject Y.hom V.hom n)
    (i : (markedMapPull Y.hom n a ⋙ markedMapPostcompAct A n V g).obj z ⟶ w) :
    let p := i.iso.inv.hom.curve.hom ≫ pullback.fst z.of.obj.curve.toBase a.left
    ∃ m : w.of.obj.curve.total ⟶ pullback Y.hom V.hom,
      m ≫ pullback.snd Y.hom V.hom = w.of.obj.curve.toBase ∧
      m ≫ pullback.fst Y.hom V.hom = p ≫ z.of.obj.map ≫ pullback.fst Y.hom U.hom ∧
      m ≫ (A.act V g).hom = w.of.obj.map := by
  intro p
  let q : w.of.obj.curve.total ⟶ pullback z.of.obj.curve.toBase a.left := i.iso.inv.hom.curve.hom
  let u := (markedMapPull Y.hom n a).obj z
  let m := q ≫ u.of.obj.map
  have h : m ≫ (A.act V g).hom = w.of.obj.map := by
    rw [show m = q ≫ u.of.obj.map from rfl, Category.assoc]
    exact i.iso.inv.hom.hom_comp_map
  refine ⟨m, ?_, ?_, h⟩
  · rw [← w.of.obj.w, ← h, Category.assoc m, A.act_snd]
  · change (q ≫ u.of.obj.map) ≫ _ = (q ≫ _) ≫ _
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (HilbertGraph.markedMapPull_map_fst Y.hom n a z)).trans (Category.assoc _ _ _).symm)

end HodgeAtoms.Stack
