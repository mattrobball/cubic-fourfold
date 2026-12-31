module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The full fibre condition of numerical degree d with respect to H. -/
@[blueprint "stable_map_polarization_degree_object_property"]
def stableMapPolarizationDegreeProperty.{u} {B : Scheme.{u}} (Y : Over B)
    (H : InvertibleSheaf Y.left) (n : ℕ) (d : ℤ) :
    (stableMapSlicePseudofunctor Y.hom n).ObjectProperty where
  prop T ξ :=
    let v := ξ.obj.of.obj
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.as.unop.left),
      HilbertGraph.fiberEulerDegree v.curve.toBase
        (v.map ≫ Limits.pullback.fst Y.hom T.as.unop.hom) H K s = d

end HodgeAtoms.Stack
