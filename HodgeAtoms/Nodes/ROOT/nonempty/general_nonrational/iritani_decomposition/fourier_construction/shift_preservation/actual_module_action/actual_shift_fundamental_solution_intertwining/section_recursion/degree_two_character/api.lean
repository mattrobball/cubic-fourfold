module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The character of an equivariant class of degree two on a class of the Borel construction is its
evaluation. -/
theorem masterCurveDegreeTwoCharacter_mk :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2)
      (β : borelGeneratedCurveSubgroup (W[X, I]).over),
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        (masterCurveCoordinates X.over I r hr hcodim g 
          (QuotientAddGroup.mk β : EquivariantNumericalCurveGroup (W[X, I]).over)) =
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation F[X, I] 2) ℂ 2 ξ).hom
        (integralToComplexHomology (borelApproximation F[X, I] 2) 2 β.val) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro ξ β
  change masterNumericalCharacter (W[X, I]).over ξ
    (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
      ((masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterCurveCoordinates X.over I r hr hcodim g (QuotientAddGroup.mk β))) = _
  rw [AddEquiv.symm_apply_apply]
  exact masterNumericalCharacter_mk _ ξ _ β

/-- The character of an equivariant class of degree two at a coordinate is the numerical
character at the corresponding equivariant numerical curve class. -/
theorem masterCurveDegreeTwoCharacter_apply :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      complexPoint_continuousSMul _
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2)
      (v : MasterCurveCoordinate N₁[X.over]),
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ v =
        masterNumericalCharacter (masterBlowup X.over I) ξ
          (masterNumericalPairingKernel X.over I r hr hcodim g ξ)
          ((masterCurveCoordinates X.over I r hr hcodim g).symm v) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro ξ v
  rfl

end HodgeAtoms
