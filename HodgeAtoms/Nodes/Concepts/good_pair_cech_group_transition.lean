module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The torus part of the Čech transition on the actual principal cover of
the good-pair mixed stage. -/
@[blueprint "good_pair_cech_group_transition"]
def EdidinGrahamStablePair.cechGroupTransition {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    let p := (a.principalProjection q).left
    StackInGroupoids.Hom (twoFibreProductStack p p)
      (schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))).X.left) := by
  let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let t := fppfTorsorCechTranslation (G := T.X) a.pair.torsorObject.π z
  exact t.vcomp (schemeStackMap (fst T.X a.pair.torsorObject.E).left)

end HodgeAtoms.Stack
