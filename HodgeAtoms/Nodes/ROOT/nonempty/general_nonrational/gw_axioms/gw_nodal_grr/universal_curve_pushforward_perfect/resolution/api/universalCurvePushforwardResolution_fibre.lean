module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.fibreAcyclic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The geometric fibres of the universal curve over geometric points of `M` are proper
arithmetic curves of topological Krull dimension at most 1 with vanishing first
cohomology of the structure sheaf — the fibre input required by the two-term spectral
sequence on the index. This is fully proved: the fibres come from the geometric-fibre
theorem on the universal curve (genus 0 stable curves, proper with dimension at most 1,
and `H¹(O_D) = 0`). -/
theorem universalCurvePushforwardResolution_fibre
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β) :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep U.proj s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)) := by
  intro k _ _ s
  obtain ⟨R, D, d, e, he, hprest, hgenus⟩ := U.geometricFibre k s
  refine ⟨R, D, d, e, he, hprest.toIsProper, ?_, ?_⟩
  · exact HodgeAtoms.HilbertGraph.topologicalKrullDim_le_one_of_atWorstNodal d
      hprest.atWorstNodalOfRelativeDimensionOne
  · letI : D.Over (Spec (.of k)) := ⟨d⟩
    exact AddCommGrpCat.isZero_iff_subsingleton.mpr
      (genusZeroCurve_structure_sheaf_h1_vanishing (X := D) hgenus)

end HodgeAtoms.Stack
