module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.ENat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_cycle_zero_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

@[blueprint "stable_map_cycle_class_component_zero"]
theorem stableMapCycleClass_component_zero
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let _ : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    let rationalHomology := fun β : Singular.IntegralSingularHomology 2 T =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
        (IntegralKronecker.homologyComparison T 2 β)
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : AlgebraicGeometry.IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    ∀ (g : Over.mk p ⟶ X), imageCycle g.left = 0 →
      cl (imageCycle g.left) = rationalHomology
        (stableMapHomologyClass X Unit (fun _ => Point.continuousMap g)) := by
  intro T chow rationalize cl _loc rationalHomology S p g hg
  let Y : SmoothProjectiveComplexVariety :=
    { scheme := X.left
      structureMap := X.hom
      smooth := SmoothOfRelativeDimension.smooth (n := N) (f := X.hom) }
  letI : Y.scheme.Over S := ⟨Y.structureMap⟩
  letI : IsGrothendieckProjective (Y.scheme ↘ S) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  letI : AlgebraicGeometry.IsNoetherian (Over.mk p).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  have hvan : stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap g) = 0 :=
    rationalCurveZeroCycleZeroHomology Y A hA g hg
  have hX : stableMapHomologyClass X Unit (fun _ => Point.continuousMap g) = 0 := hvan
  have hcl : cl (imageCycle g.left) = 0 := by
    rw [hg]
    exact map_zero cl
  rw [hcl, hX]
  show (0 : Singular.Homology ℚ T 2) =
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
      (IntegralKronecker.homologyComparison T 2 0)
  rw [map_zero, map_zero]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
