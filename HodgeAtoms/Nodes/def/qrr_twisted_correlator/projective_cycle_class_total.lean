module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.RingTheory.TensorProduct.IsDomain

public noncomputable section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The rational homology class `cl(z) ∈ H_{2k}(X(ℂ), ℚ)` of a rational cycle class `z ∈ CH_k(X)_ℚ`
on an integral projective complex variety, in the total homology `⨁_n H_n(X(ℂ), ℚ)`. It is zero
for `k < 0`. -/
@[blueprint "projective_cycle_class_total"]
def projectiveCycleClassTotal
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] (k : ℤ) :
    TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left k) →ₗ[ℚ]
      ⨁ n : ℕ, ↥(Homology ℚ (TopCat.of (ComplexPoint X)) n) :=
  match k with
  | .ofNat n =>
      (DirectSum.lof ℚ ℕ (fun i => ↥(Homology ℚ (TopCat.of (ComplexPoint X)) i)) (2 * n)).comp
        (projectiveCycleClass X (.ofNat n))
  | .negSucc _ => 0

end HodgeAtoms
