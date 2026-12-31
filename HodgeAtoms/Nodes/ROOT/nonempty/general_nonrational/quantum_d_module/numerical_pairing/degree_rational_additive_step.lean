module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup curveEquivalence)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- Additive step: checking the equality on the curve basis implies it for every one-cycle. -/
@[blueprint "degree_rational_additive_step"]
theorem degreeRationalAdditiveStep
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [CompactSpace X.left]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let degree := oneCyclePairing X.hom
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let c₁Q := fun L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left =>
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N L))
    ((∀ (x : {y : X.left // Order.height y = 1}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left),
      let e := (curveEquivalence X.left).symm (Finsupp.single x 1)
      mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl e) = (degree L e : ℚ)) →
     (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
      (Z : oneCycleGroup X.left),
      mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl Z) = (degree L Z : ℚ))) := by
  intro T degree chow rationalize cl c₁Q h_basis L Z
  classical
  let ι := {x : X.left // Order.height x = 1}
  let coords := curveEquivalence X.left
  let pairing : oneCycleGroup X.left →+ ℚ :=
    ((mixedKroneckerPairing ℚ T 2 (c₁Q L)).toAddMonoidHom).comp cl
  let degreeQ : oneCycleGroup X.left →+ ℚ :=
    { toFun := fun z => (degree L z : ℚ)
      map_zero' := by simp
      map_add' := by intro z w; simp }
  have h_basis' (x : ι) :
      pairing (coords.symm (Finsupp.single x 1)) =
        degreeQ (coords.symm (Finsupp.single x 1)) := by
    simpa [pairing, degreeQ, coords] using h_basis x L
  have h_single (x : ι) (n : ℤ) :
      pairing (coords.symm (Finsupp.single x n)) =
        degreeQ (coords.symm (Finsupp.single x n)) := by
    have hscale : coords.symm (Finsupp.single x n) =
        n • coords.symm (Finsupp.single x 1) := by
      apply coords.injective
      ext y
      by_cases hy : y = x <;> simp [hy]
    simp only [hscale, map_zsmul, h_basis' x]
  have hcoord (f : ι →₀ ℤ) :
      pairing (coords.symm f) = degreeQ (coords.symm f) := by
    induction f using Finsupp.induction with
    | zero => simp [pairing, degreeQ]
    | single_add x n f hx hn hf =>
        simp only [map_add, h_single x n, hf]
  have hmaps : pairing = degreeQ := by
    ext z
    simpa using hcoord (coords z)
  change pairing Z = degreeQ Z
  rw [hmaps]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
