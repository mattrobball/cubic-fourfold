module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph



local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

/-- The marked scheme in universe 0: the scheme underlying the open
`D.marked.locus` of the n-fold fiber power of the curve pulled back over the
unmarked locus. -/
abbrev markedScheme {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq) : Scheme.{0} :=
  letI := D.unmarked.locallyOfFinitePresentation
  Scheme.Opens.toScheme (D.marked.locus :
    Scheme.Opens (sectionTupleScheme
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) (Fin n)))


section General












end General


end HodgeAtoms.HilbertGraph
