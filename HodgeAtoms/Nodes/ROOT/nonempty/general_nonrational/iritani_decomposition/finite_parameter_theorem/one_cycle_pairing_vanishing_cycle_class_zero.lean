module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- If every divisor degree pairing of an integral one-cycle vanishes, its
rational cycle class (as in `numericalPairing`) is zero. -/
@[blueprint "one_cycle_pairing_vanishing_cycle_class_zero"]
theorem oneCyclePairingVanishing_cycleClass_eq_zero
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
    ∀ Z : oneCycleGroup X.left, (∀ L, oneCyclePairing X.hom L Z = 0) → cl Z = 0 := by
  dsimp only
  intro Z hZ
  set T := TopCat.of (ComplexPoint X) with hT
  set cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
    (projectiveCycleClass X 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp
        ((cycleClass (X := X.left) (k := 1)).comp
          (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
            fun _ hZ => mem_cyclesOfDimension_iff.mpr
              (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))) with hcl
  have hvan := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing X N).1 Z hZ
  obtain ⟨_, _, _, hkron, _⟩ := liebermanRationalStructure X N
  have hkron' : ∀ x (c : Singular.Homology ℚ T 2),
      mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 x) c =
        (mixedKroneckerPairing ℚ T 2 x c : ℂ) := fun x c => hkron x c
  have key : ∀ η : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      mixedKroneckerPairing ℚ T 2 η (cl Z) = 0 := by
    intro η
    have h := hvan (rationalToComplexCohomology T 2 η)
    rw [hkron' η (cl Z)] at h
    exact_mod_cast h
  apply (Module.forall_dual_apply_eq_zero_iff ℚ (cl Z)).mp
  intro φ
  let η := (T.singularCohomologyDualEquiv 2).symm φ
  have hη : (T.singularCohomologyDualEquiv 2) η = φ :=
    LinearEquiv.apply_symm_apply _ _
  have hφ : φ (cl Z) = mixedKroneckerPairing ℚ T 2 η (cl Z) := by
    rw [← hη, TopCat.singularCohomologyDualEquiv_apply,
      mixedKroneckerPairing_rat_apply]
  rw [hφ]
  exact key η

end HodgeAtoms
