module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph



local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w


local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "P" e => relativeProjectiveE Base e

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left) (d : ℕ)

/-- The universal curve over the marked incidence space. -/
abbrev markedCurve : Scheme.{0} :=
  pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget










end General


end HodgeAtoms.HilbertGraph
