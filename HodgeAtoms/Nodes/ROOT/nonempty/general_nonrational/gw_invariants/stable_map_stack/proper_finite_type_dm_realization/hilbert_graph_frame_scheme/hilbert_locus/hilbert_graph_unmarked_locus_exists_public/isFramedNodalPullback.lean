module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph



/-- The graph condition, nodal genus-zero condition and frame condition on a family
pulled back to a test scheme. The frame is the base-change map from
`t^* (q_* L)` to `(π_T)_* (p_T^* L)`, where `t = a ≫ s`. -/
def isFramedNodalPullback {B Q X S T : Scheme.{0}} (q : Q ⟶ B)
    (L : InvertibleSheaf Q) (π : X ⟶ S) (p : X ⟶ Q) (s : S ⟶ B)
    (hp : p ≫ q = π ≫ s) (a : T ⟶ S) : Prop :=
  let t : T ⟶ B := a ≫ s
  let π_T := pullback.snd π a
  let p_T := pullback.fst π a ≫ p
  let hsq : p_T ≫ q = π_T ≫ t := by
    rw [Category.assoc, hp, pullback.condition_assoc]
  IsClosedImmersion (graphPullback π p s q hp a) ∧
    AtWorstNodalOfRelativeDimensionOne π_T ∧
    Stack.GenusZero π_T ∧
    IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk hsq)).app L.obj)






/-- The closed-graph, nodal and genus-zero components of the framed nodal pullback
condition. -/
theorem isFramedNodalPullback_components {B Q X S T : Scheme.{0}} (q : Q ⟶ B)
    (L : InvertibleSheaf Q) (π : X ⟶ S) (p : X ⟶ Q) (s : S ⟶ B)
    (hp : p ≫ q = π ≫ s) (a : T ⟶ S)
    (h : isFramedNodalPullback q L π p s hp a) :
    IsClosedImmersion (graphPullback π p s q hp a) ∧
      AtWorstNodalOfRelativeDimensionOne (pullback.snd π a) ∧
      Stack.GenusZero (pullback.snd π a) :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end HodgeAtoms.HilbertGraph
