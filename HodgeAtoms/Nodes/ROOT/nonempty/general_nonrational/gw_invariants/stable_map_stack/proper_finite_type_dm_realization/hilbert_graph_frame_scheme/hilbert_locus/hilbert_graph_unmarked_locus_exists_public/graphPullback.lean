module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph


/-- The closed graph over a test scheme, obtained by pulling back the universal graph
along the point of the Hilbert scheme. The two projections to the factors of its ambient
scheme are obtained by composing with the corresponding pullback projections. -/
def graphPullback {B X S W T : Scheme.{0}} (π : X ⟶ S) (v : X ⟶ W)
    (s : S ⟶ B) (w : W ⟶ B) (hv : v ≫ w = π ≫ s) (a : T ⟶ S) :
    pullback π a ⟶ pullback (a ≫ s) w :=
  pullback.lift (pullback.snd π a) (pullback.fst π a ≫ v) (by
    simp only [Category.assoc, hv, pullback.condition_assoc])







end HodgeAtoms.HilbertGraph
