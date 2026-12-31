module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Order.PSigma

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- Normalize the actual Fourier images of the dressed unit in their three
ordinary rulings. A superadditive Laurent pole bound describes the smaller
complete chart at the center; its constant-monomial reduction is at w=0. -/
@[blueprint "geometric_fourier_unit_factorization"]
def GeometricFourierUnitFactorization (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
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
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    Module.Basis (Fin N) A H → (one : Fin N) → (degree : Fin N → ℕ) →
      MasterFourierParameterSpace X I r hr codimension g (bulk degree) → Prop := by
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
  let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let CX := lat.2.1.2.1
  let Ct := lat.2.1.2.2
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let survives (cone : AddSubmonoid Λ) (q l : Λ) :=
    l ∈ cone ∧ l - q ∉ cone ∧ ∀ d ∈ QW, d ≠ 0 → l - d ∉ cone
  let norm {Y : Type} [TopologicalSpace Y] (cone : AddSubmonoid Λ) (q lead : Λ)
      {weight : Λ → ℤ} {weightJ : J → ℤ}
      (P : FourierChartFactors Y Λ J cone weight weightJ) :=
    ∀ l, survives cone q l →
      P.primary l 0 = (if l = lead then 1 else 0) ∧
      P.regular l 0 = (if l = 0 then 1 else 0)
  exact fun b one degree P =>
    let p (d : D) (m : J →₀ ℕ) : (Fin N × ℕ) →₀ A :=
      if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0
    norm CX (0, ![0,-1,1]) (0, ![1,0,-1]) P.source ∧
    norm Ct (0, ![0,1,-1]) (0, ![0,0,1]) P.blowup ∧
    (∀ j, ∃ bound : Λ → (J →₀ ℕ) → ℕ,
      bound 0 0 = 0 ∧
      (∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
      (∀ l m k, k < -(bound l m : ℤ) →
        (P.center j).primary (l,k) m = 0 ∧ (P.center j).regular (l,k) m = 0) ∧
      (∀ d, -(bound (ex.2.2 d).1 0 : ℤ) ≤ (ex.2.2 d).2) ∧
      (∀ k : ℤ, k ≤ 0 → (P.center j).primary (0,k) 0 = 0 ∧
        (P.center j).regular (0,k) 0 = if k = 0 then 1 else 0)) ∧
    ∃ f bx bt cz,
      MasterFourierDressedSeries X I g N b degree p f ∧
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz ∧
      OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
        P.source.primary P.source.regular bx ∧
      OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
        P.blowup.primary P.blowup.regular bt ∧
      ∀ j, OrdinaryFourierSolutionValue Z (bulk degree) ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (P.center j).primary (P.center j).regular (cz j)

end HodgeAtoms
