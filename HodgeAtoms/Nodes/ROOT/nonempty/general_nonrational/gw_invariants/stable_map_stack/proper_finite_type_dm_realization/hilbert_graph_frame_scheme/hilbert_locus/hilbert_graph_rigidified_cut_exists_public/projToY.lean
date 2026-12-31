module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph


/-- Projection onto `Y` of the curve cut out by `I` and pulled back along `a`.
The base scheme `B` is arbitrary: `W` and `Y` lie over `B`, and `r` lies over `B`. -/
def projToY {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B) (r : W ⟶ Y.left)
    (hr : r ≫ Y.hom = w) :
    pullback (I.subschemeι ≫ pullback.fst s w) a ⟶ Y.left := by
  exact targetMap w s I a Y r hr ≫
    pullback.snd (a ≫ s) Y.hom

/-- The projection to the target lies over the base structure map of the pulled-back
curve. -/
theorem projToY_comp_hom {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B) (r : W ⟶ Y.left)
    (hr : r ≫ Y.hom = w) :
    projToY w s I a Y r hr ≫ Y.hom =
      pullback.snd (I.subschemeι ≫ pullback.fst s w) a ≫ a ≫ s := by
  rw [projToY, Category.assoc, ← pullback.condition, ← Category.assoc, targetMap_fst]

/-- The projection to the target is the graph projection to the target. -/
theorem projToY_eq {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B) (r : W ⟶ Y.left)
    (hr : r ≫ Y.hom = w) :
    projToY w s I a Y r hr =
      pullback.fst (I.subschemeι ≫ pullback.fst s w) a ≫
        I.subschemeι ≫ pullback.snd s w ≫ r := by
  rw [projToY, targetMap_snd]




section General












end General


end HodgeAtoms.HilbertGraph
