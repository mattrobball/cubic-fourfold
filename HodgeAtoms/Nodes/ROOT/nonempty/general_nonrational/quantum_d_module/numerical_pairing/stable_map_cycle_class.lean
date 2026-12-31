module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class.component
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import Hironaka.AnalyticSpace.KSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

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

/-- Rational cycle class of a stable-map image equals its rational homology class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class"]
theorem numericalPairingStableMapCycleClass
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
    (∀ {n : ℕ} {β : Singular.IntegralSingularHomology 2 T}
        (F : Stack.GenusZeroStableMap X n β (Over.mk (𝟙 (Spec (.of ℂ))))),
      cl (markedMapPointImageCycle X.hom F.toStableMap.obj) =
        rationalHomology β) := by
  dsimp only
  intro n β F
  obtain ⟨V, hV, g, hcycles, hβ⟩ :=
    stableMapPoint_normalizedComponentSums X F
  letI := hV
  classical
  rw [hcycles, ← hβ]
  simp only [map_sum, stableMapHomologyClass, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro v hv
  simpa [stableMapHomologyClass] using stableMapCycleClass_component X N (g v)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
