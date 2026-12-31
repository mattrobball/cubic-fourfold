module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.cochain_naturality
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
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
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Order.Separable
import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Closeds
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.FiberBundle.Separation

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Pullback along a compatible isomorphism of smooth connected projective complex varieties
maps each ULift Hodge component `H^{r,s}` of `Y'` into that of `Y`, and sends every degree-`2p`
rational Hodge class of `Y'` to one of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_class_pullback"]
theorem hodgeClassPullback_of_iso
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let d := TopologicalSpace.dim Y.scheme
    let d' := TopologicalSpace.dim Y'.scheme
    letI : SmoothOfRelativeDimension d Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : SmoothOfRelativeDimension d' Y'.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y'.scheme) Y'.structureMap)
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    letI : IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y'.analyticPoint :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d' → ℂ) ∞ Y'.analyticPoint)
    (∀ (r s : ℕ) (y : _),
      y ∈ hodgeComponentULift (E := Fin d' → ℂ) Y'.analyticPoint r s →
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (r + s)).hom y ∈
        hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint r s) ∧
    (∀ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p)),
      ∃ (b : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (2 * p)).hom
            ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a) =
          (complexCoefficients Y.analyticPoint (2 * p)).1.1 b) := by
  intro eTop d d'
  let : SmoothOfRelativeDimension d Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  let : SmoothOfRelativeDimension d' Y'.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y'.scheme) Y'.structureMap)
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  let : IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y'.analyticPoint :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d' → ℂ) ∞ Y'.analyticPoint)
  let eOver : Y.over ⟶ Y'.over := Over.homMk e.hom he
  obtain ⟨_, hULiftHomInvNat, _, hCoeffNat⟩ :=
    singularCochainULift_and_coeffChange_naturality Y Y' e he
  have hCompULift : ∀ (r s : ℕ) (y : _),
      y ∈ hodgeComponentULift (E := Fin d' → ℂ) Y'.analyticPoint r s →
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (r + s)).hom y ∈
        hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint r s := by
    intro r s y hy
    rcases hy with ⟨w, hw, rfl⟩
    have hTop : eTop = TopCat.ofHom (Point.continuousMap eOver) :=
      TopCat.ext (fun _ => rfl)
    refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        eTop (r + s)).hom w, ?_, (hULiftHomInvNat ℂ eTop (r + s) w).symm⟩
    rw [hTop]
    exact holomorphic_pullback_mem_deRhamHodge Y.over Y'.over d d' eOver r s w hw
  let : ∀ (W : SmoothProjectiveComplexVariety) (n : ℕ),
      Module ℚ ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of W.analyticPoint))) :=
    fun _ _ => Module.compHom _ (algebraMap ℚ ℂ)
  let : ∀ (W : SmoothProjectiveComplexVariety) (n : ℕ),
      IsScalarTower ℚ ℂ ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of W.analyticPoint))) :=
    fun _ _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hHdg : ∀ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p)),
      ∃ (b : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (2 * p)).hom
            ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a) =
          (complexCoefficients Y.analyticPoint (2 * p)).1.1 b := by
    intro p a
    have hHdgY' : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p) =
        ((((two_mul p).symm ▸ hodgeComponentULift (E := Fin d' → ℂ) Y'.analyticPoint p p :
          Submodule ℂ _).restrictScalars ℚ).comap (complexCoefficients Y'.analyticPoint (2 * p)).1.1) :=
      pureHodgeClass_eq_inverseImage p _ _ _ (pureHodgeStructureDegree_piece Y' p)
    have hHdgY : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) =
        ((((two_mul p).symm ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p :
          Submodule ℂ _).restrictScalars ℚ).comap (complexCoefficients Y.analyticPoint (2 * p)).1.1) :=
      pureHodgeClass_eq_inverseImage p _ _ _ (pureHodgeStructureDegree_piece Y p)
    let b0 := (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
      (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop (2 * p)).hom a.1
    have hb0_mem : b0 ∈ HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) := by
      rw [hHdgY]
      change (complexCoefficients Y.analyticPoint (2 * p)).1.1 b0 ∈
        ((two_mul p).symm ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p : Submodule ℂ _)
      rw [← hCoeffNat (2 * p) a.1]
      have ha_mem : (complexCoefficients Y'.analyticPoint (2 * p)).1.1 a.1 ∈
          ((two_mul p).symm ▸ hodgeComponentULift (E := Fin d' → ℂ) Y'.analyticPoint p p : Submodule ℂ _) :=
        (SetLike.ext_iff.mp hHdgY' a.1).mp a.2
      have hcast : ∀ (k : ℕ) (hk : p + p = k) (y : _),
          y ∈ (hk ▸ hodgeComponentULift (E := Fin d' → ℂ) Y'.analyticPoint p p : Submodule ℂ _) →
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop k).hom y ∈
            (hk ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p p : Submodule ℂ _) := by
        intro k hk y hy
        subst hk
        exact hCompULift p p y hy
      exact hcast (2 * p) (two_mul p).symm _ ha_mem
    exact ⟨⟨b0, hb0_mem⟩, hCoeffNat (2 * p) a.1⟩
  exact ⟨hCompULift, hHdg⟩

end HodgeAtoms
