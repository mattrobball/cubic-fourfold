module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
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


/-- The sum over the fixed components of the products of the two ordered fundamental solutions,
over all splittings of the class and of the word. -/
@[blueprint "seidel_word_fixed_sum"]
def seidelWordFixedSum (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    (H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) →
      (D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H) →
      ∀ {J : Type} [LinearOrder J], (J → H) → (J → ℕ) →
      MasterCurveCoordinate N₁[X.over] → H → List J → H → ℕ → A :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  fun B cor _ _ cls deg d a w b nb =>
    ∑ j, ∑ᶠ p : D[X, I] × D[X, I],
      if κ[p.1] + κ[p.2] = d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k then
        ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r' := Uᶜ.sort (· ≤ ·)
          (((-1 : ℤ) ^ (nb * ((r'.map w.get).map deg).sum) *
            bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r').get : ℤ) : A) *
            seidelComponentForm X I r hr hcodim g k
              (borelWordSolution W[X, I] B cor p.1 ((l.map w.get).map cls) a)
              (borelWordSolution W[X, I] B cor p.2 ((r'.map w.get).map cls) b) j
      else 0

end HodgeAtoms
