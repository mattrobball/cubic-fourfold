module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import Mathlib.Topology.AlexandrovDiscrete

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

/-- The universal family is classified by the identity of the relative bihomogeneous
Hilbert scheme. -/
def universalIdeal {S : Scheme.{0}} (W : Scheme.{0}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    {I : (pullback (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w).IdealSheafData //
      hilbertFiberCondition W w L₁ L₂ poly
        (bihomogeneousHilbertScheme W w L₁ L₂ hA poly) I} := by
  letI := private_decl% (bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly)
  let F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
  exact F.reprx








end HodgeAtoms.HilbertGraph
