module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.transition_self
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.transition_cocycle

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Glue the topological line bundle using the regular transition units of the given
algebraic frames, evaluated on the space of rational points with its analytic topology. -/
@[blueprint "topological_line_bundle_on_points"]
noncomputable def topologicalLineBundleOnPoints
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) :
    @VectorBundleCore K (Point K Y) K _ _ _ Point.analyticTopology t.I := by
  classical
  let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose
  have hg : ∀ i j,
      M.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          M.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso j)) :=
    fun i j => (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose_spec
  have hcover := (Opens.coversTop_iff (Y.left : Type) t.X).mp t.coversTop
  refine
    { baseSet := fun i => Point.overOpen (t.X i)
      isOpen_baseSet := fun i => Point.isOpen_overOpen (t.X i)
      indexAt := fun z => (hcover.exists_mem z.underlying).choose
      mem_baseSet_at := fun z => (hcover.exists_mem z.underlying).choose_spec
      coordChange := fun i j z =>
        Point.evaluate (t.X i ⊓ t.X j) (g i j) z • ContinuousLinearMap.id K K
      coordChange_self := ?_
      continuousOn_coordChange := ?_
      coordChange_comp := ?_ }
  · intro i z hz v
    change Point.evaluate (t.X i ⊓ t.X i) (g i i) z • v = v
    rw [generalAnalyticLineBundle_transition_self Y M t g hg i z hz, one_smul]
  · intro i j
    have heval : ContinuousOn
        (fun z : Point K Y => Point.evaluate (t.X i ⊓ t.X j) (g i j) z)
        (Point.overOpen (t.X i) ∩ Point.overOpen (t.X j)) := by
      rw [continuousOn_iff']
      intro V hV
      refine ⟨Point.overOpen (t.X i ⊓ t.X j) ∩
        (fun z : Point K Y => Point.evaluate (t.X i ⊓ t.X j) (g i j) z) ⁻¹' V,
        Point.isOpen_overOpen_inter_preimage (t.X i ⊓ t.X j) (g i j) V hV, ?_⟩
      ext z
      simp only [Point.overOpen, Opens.mem_inf, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_preimage]
      tauto
    exact heval.smul continuousOn_const
  · intro i j k z hz v
    change Point.evaluate (t.X j ⊓ t.X k) (g j k) z •
      (Point.evaluate (t.X i ⊓ t.X j) (g i j) z • v) =
        Point.evaluate (t.X i ⊓ t.X k) (g i k) z • v
    rw [← mul_smul, generalAnalyticLineBundle_transition_cocycle Y M t g hg i j k z hz]

end HodgeAtoms
