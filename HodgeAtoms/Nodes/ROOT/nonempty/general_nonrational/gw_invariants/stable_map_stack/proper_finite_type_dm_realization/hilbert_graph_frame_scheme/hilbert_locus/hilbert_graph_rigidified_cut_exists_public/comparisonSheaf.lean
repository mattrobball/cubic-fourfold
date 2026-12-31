module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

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







/-- The pullback of an invertible sheaf along a morphism from the source curve, tensored
with the dual of the stable-map polarization of the underlying pointed curve. -/
def comparisonSheaf.{u} {V B Q Y : Scheme.{u}} {p : V ⟶ B} {n : ℕ}
    (F : PrestableMap p n) (pP : F.curve.total ⟶ Q) (fY : F.curve.total ⟶ Y)
    (L : InvertibleSheaf Q) (H : InvertibleSheaf Y) :
    InvertibleSheaf F.curve.total :=
  InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback pP).obj L)
    (InvertibleSheaf.dual (stableMapPolarization F.curve fY H))

