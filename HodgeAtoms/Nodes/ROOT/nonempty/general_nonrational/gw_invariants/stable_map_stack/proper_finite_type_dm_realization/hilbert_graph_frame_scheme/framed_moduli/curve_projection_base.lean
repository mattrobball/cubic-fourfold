module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_curve_maps.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

/-- The projection of the universal curve of a stable map to the frame space lies over the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.curve_projection_base"]
theorem FiberwiseStableTrivial.toFrame_comp {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} {D : Loci w s I n qB L q hq}
    [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
    {Y : Over B} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w} {H : InvertibleSheaf Y.left}
    {T : Scheme.{0}} {a : T ⟶ markedScheme D} (U : FiberwiseStableTrivial D Y r hr H a) :
    (U.iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D) ≫ qB =
      U.F.curve.toBase ≫ testBase D a := by
  let g₁ : markedCurve D ⟶ pullback (πΓ(I, s, w)) D.unmarked.inclusion := pullback.fst _ _
  let g₂ : pullback (πΓ(I, s, w)) D.unmarked.inclusion ⟶ I.subscheme := pullback.fst _ _
  have h₁ : g₁ ≫ pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion =
      curveToMarked D ≫ D.marked.forget := pullback.condition
  have h₂ : g₂ ≫ πΓ(I, s, w) =
      pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion ≫ D.unmarked.inclusion := pullback.condition
  have h₃ : projToP D ≫ qB = curveToMarked D ≫ markedToHilbert D.marked D.unmarked.inclusion ≫ s := by
    have h₄ : (g₁ ≫ g₂ ≫ I.subschemeι ≫ pullback.snd s w ≫ q) ≫ qB =
        g₁ ≫ (g₂ ≫ πΓ(I, s, w)) ≫ s := by
      simp only [Category.assoc, hq, pullback.condition]
    have h₅ : projToP D = g₁ ≫ g₂ ≫ I.subschemeι ≫ pullback.snd s w ≫ q := projToP_eq D
    rw [h₅, h₄, h₂, markedToHilbert_def, Category.assoc, ← Category.assoc g₁, h₁]
    simp only [Category.assoc]
  have h₆ : (pullback.fst (curveToMarked D) a ≫ projToP D) ≫ qB =
      pullback.snd (curveToMarked D) a ≫ testBase D a := by
    rw [testBase_def, Category.assoc, h₃, ← Category.assoc, pullback.condition, Category.assoc]
  exact (Category.assoc _ _ _).trans ((congrArg (U.iso.hom ≫ ·) h₆).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ testBase D a) U.iso_toBase)))

end HodgeAtoms.HilbertGraph
