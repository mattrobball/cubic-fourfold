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





/-- The projection to the ambient scheme commutes with the structure morphism of
the universal family. The base scheme is arbitrary. -/
theorem graph_comm {B W S : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) {Q : Scheme.{0}} (qB : Q ⟶ B)
    (q : W ⟶ Q) (hq : q ≫ qB = w) :
    (I.subschemeι ≫ pullback.snd s w ≫ q) ≫ qB =
      (I.subschemeι ≫ pullback.fst s w) ≫ s := by
  simp only [Category.assoc, hq, ← pullback.condition]




end HodgeAtoms.HilbertGraph
