module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import Mathlib.Algebra.MonoidAlgebra.Grading

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- In the blowup chamber, the lattice weight of the exponent `q = y S⁻¹` of the
exceptional parameter `𝔮` is `2 (r - 1)`. -/
theorem blowupChart_qExponent_weight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 (qExponent NX) =
      2 * ((r : ℤ) - 1) := by
  intro NX
  letI : X.over.left.Over S := ⟨X.over.hom⟩
  have : IsProper (X.over.left ↘ S) := by
    change IsProper X.over.hom
    infer_instance
  change 2 * degreeOnNumericalQuotient (X.over.left ↘ S) _ 0 + 4 * 0 + 2 * (r : ℤ) * 1 +
    2 * (-1) = 2 * ((r : ℤ) - 1)
  rw [map_zero]
  ring

/-- In the blowup chamber, the regular factor at the exponent `q = y S⁻¹` of the
exceptional parameter and the empty bulk monomial vanishes in every codimension
`r ≥ 2`: its degree constraint `n + 2k + 2(r-1) = 0` has no solution in
`n, k ≥ 0`. -/
theorem blowupChart_qExponent_regular_eq_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) (degree : Fin N → ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    ∀ (P : MasterFourierParameterSpace X I r hr codimension g bulk),
      P.blowup.regular (qExponent NX) 0 = 0 := by
  intro F A H J bulk NX P
  have hw : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (qExponent NX) = 2 * ((r : ℤ) - 1) :=
    blowupChart_qExponent_weight X I r hr codimension g
  ext k n
  by_contra h
  have hdeg := P.blowup.regular_degree (qExponent NX) 0 k n h
  simp only [Finsupp.sum_zero_index] at hdeg
  rw [hw] at hdeg
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  linarith

/-- In the blowup chamber, the primary factor at the exponent `q = y S⁻¹` of the
exceptional parameter and the empty bulk monomial is supported in cohomological
degree `4 - 2r`: every other component vanishes in every codimension `r ≥ 2`. -/
theorem blowupChart_qExponent_primary_eq_zero_of_ne
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) (degree : Fin N → ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    ∀ (P : MasterFourierParameterSpace X I r hr codimension g bulk),
      ∀ n : ℕ, n ≠ 0 → (P.blowup.primary (qExponent NX) 0) n = 0 := by
  intro F A H J bulk NX P n hn
  by_contra h
  have hdeg := P.blowup.primary_degree (qExponent NX) 0 n h
  simp only [Finsupp.sum_zero_index] at hdeg
  have hw : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (qExponent NX) = 2 * ((r : ℤ) - 1) :=
    blowupChart_qExponent_weight X I r hr codimension g
  rw [hw] at hdeg
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  linarith

end HodgeAtoms
