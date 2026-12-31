module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.Module.ModuleTopology

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Cohomological cycle class commutes with proper pushforward via Poincaré duality. -/
@[blueprint "blowdown_cycle_pushforward"]
theorem blowdown_cycle_pushforward
    (X Z : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth X.hom] [Smooth Z.hom]
    [SmoothOfRelativeDimension 4 X.hom] [SmoothOfRelativeDimension 4 Z.hom]
    (p : X ⟶ Z) [IsProper p.left] (hk : 2 ≤ 4)
    (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (2 : ℤ))) :
    projectiveCohomologicalClass Z 4 (2 : ℤ)
        (TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap a) =
      (smoothProjectivePoincareDuality Z 4 2 hk).toLinearMap
        (AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map p)
          ((smoothProjectivePoincareDuality X 4 2 hk).symm.toLinearMap
            (projectiveCohomologicalClass X 4 (2 : ℤ) a))) := by
  have hCoh (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
      (b : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (2 : ℤ))) :
      projectiveCohomologicalClass X 4 (2 : ℤ) b =
        (smoothProjectivePoincareDuality X 4 2 hk).toLinearMap
          (projectiveCycleClass X (2 : ℤ) b) := by
    unfold projectiveCohomologicalClass
    rfl
  have hpush : projectiveCycleClass Z (2 : ℤ)
        (TensorProduct.map LinearMap.id
          (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap a) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map p)
        (projectiveCycleClass X (2 : ℤ) a) := by
    rw (config := { transparency := .all })
      [projectiveCycleClass_ofNat, projectiveCycleClass_ofNat]
    let pushH : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * 2) →ₗ[ℚ]
        AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * 2) :=
      AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map p)
    change _ = pushH _
    induction a using TensorProduct.inductionOn with
    | tmul q b =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        have hTensor : q ⊗ₜ[ℤ] b = q • ((1 : ℚ) ⊗ₜ[ℤ] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hTensor, (Classical.choose rationalEquivalenceAndProperPushforward X 2).map_smul,
          pushH.map_smul]
        exact (Classical.choose_spec rationalEquivalenceAndProperPushforward X Z 2 p q b).1
    | add b c hb hc =>
        simp only [map_add, hb, hc]
  rw [hCoh Z, hCoh X, hpush]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

end HodgeAtoms
