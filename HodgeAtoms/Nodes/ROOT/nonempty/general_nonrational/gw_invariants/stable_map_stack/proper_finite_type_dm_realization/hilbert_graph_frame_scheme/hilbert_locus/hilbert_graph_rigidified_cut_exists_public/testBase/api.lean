module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The structure map of a test scheme over the marked incidence space. -/
theorem testBase_def {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB O1 q hq)
    [LocallyOfFinitePresentation
      (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    {T : Scheme.{0}} (a : T ⟶ markedScheme D) :
    testBase D a = a ≫ markedToHilbert D.marked D.unmarked.inclusion ≫ s := by
  rfl

end HodgeAtoms.HilbertGraph
