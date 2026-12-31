module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.hilbert_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

/-- On every geometric fibre of a stable map of genus zero and degree `d`, the structure sheaf has the
graph polynomial as bihomogeneous Hilbert polynomial for the polarization and the pullback of the
hyperplane class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_polynomial"]
theorem exists_fibre_hilbertPolynomial (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1)
    [IsClosedImmersion i.left] (S : Over (Spec (.of ℂ)))
    (v : MarkedMapObject Y.over.hom S.hom n) (hStable : PrestableMap.IsStableMap v.of.obj)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)) = (d : ℤ))
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S.left) :
    letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
      ⟨pullback.snd v.of.obj.curve.toBase y⟩
    ∃ _ : IsGrothendieckProjective (pullback v.of.obj.curve.toBase y ↘ Spec (.of K)),
      HasBihomogeneousHilbertPolynomial K (pullback v.of.obj.curve.toBase y)
        (InvertibleSheaf.trivial _).obj
        ((InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y)).obj
          (stableMapPolarization v.of.obj.curve
            (v.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
            ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)))
        ((InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y ≫
          v.of.obj.map ≫ pullback.fst Y.over.hom S.hom)).obj
            ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
        (graphPolynomial (3 * d + n - 2) d) := by
  obtain ⟨j, hj, hjB, ρ, -, -, g, hgB, -, -, -, hP, -⟩ :=
    boundedPolarizationHilbertPolynomial n d hd Y N i S v hStable v.of.property hDeg K y
  rw [graphPolynomial_def]
  exact ⟨_, hP⟩

end HodgeAtoms.HilbertGraph
