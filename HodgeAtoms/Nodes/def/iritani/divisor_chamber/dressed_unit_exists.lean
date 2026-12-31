module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values.core

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Classical MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- For every actual homogeneous basis and unit element, there is a dressed series with
the unit input at `(0, 0)`. -/
theorem exists_masterFourierDressedSeries_unit
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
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
    let M := J →₀ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (one : Fin N), b one = 1 →
        ∃ f : D → M → LocalizedBorelLoopCohomology F ℂ,
          MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then
              Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0) f := by
  intro F A H J M D b degree hb one hone
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let wt (d : D) : ℤ :=
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
        (masterBlowupCurveEquiv X.over I d.val))
  let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
    fun d m => if d = 0 ∧ m = 0 then
      Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0
  have hwt0 : wt (0 : D) = 0 := by
    have hcurve0 : masterBlowupCurveEquiv X.over I ((0 : D).val) = 0 := by
      exact (masterBlowupCurveEquiv X.over I).map_zero
    simp [wt, hcurve0]
  have hp : FourierPositiveInputWeight wt θ degree (degree one) p := by
    refine fourierPositiveInputWeight_constant wt hwt0 θ degree (degree one)
      (Finsupp.single one 1) ?_ p ?_ ?_
    · intro a k hk
      by_cases ha : one = a
      · subst a
        by_cases h : k = 0
        · simp [h]
        · simp [Polynomial.coeff_one, h] at hk
      · simp [ha] at hk
    · simp [p]
    · intro d m h
      simp [p, h]
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  obtain ⟨R, hR⟩ :=
    exists_masterFourierDressedSeries_of_weight X I r hr codimension g ω N
      b degree hb (degree one) p hp
  exact ⟨_, hR⟩

end HodgeAtoms
