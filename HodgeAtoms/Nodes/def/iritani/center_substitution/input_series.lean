module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.active_degree_bound
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.center_substitution.input_bounds
import HodgeAtoms.Nodes.«def».iritani.center_substitution.master_j_exists
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import Mathlib.Algebra.Ring.Int.Parity

public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "Master[" X "," I "]" => masterBlowup (SmoothProjectiveComplexVariety.over X) I
local notation "Center[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1

/-- The restricted master J-function supplies the coefficient bounds, zero
constant, weight equation and parity required by the substitution kernel. -/
theorem masterCenterInputSeries_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (Master[X,I]).left) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let _W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let F := ComplexPoint Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let BW := Fin K ×ₗ ℕ
    let BZ := J ×ₗ (ℕ ×ₗ ℤ)
    let MW := BW →₀ ℕ
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let bulkWeight (b : BW) : ℤ := 2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let k (b : BZ) : ℤ := (ofLex (ofLex b).2).2
    let label (b : BZ) : ℤ := degree (ofLex b).1
    let w (b : BZ) : ℤ := 2 - label b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
    ∃ (f : DW → MW → LocalizedBorelLoopCohomology F ℂ)
      (e : DW → MW → LaurentSeries (LaurentPolynomial HZ)),
      MasterEquivariantJFunction X I g frame f ∧
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (e d m)) ∧
      let a := fun (b : BZ) => centerDescendantInputCoefficient φZ e
        (ofLex b).1 (ofLex (ofLex b).2).1 (k b)
      (∀ b, a b 0 0 = 0) ∧
      (∀ d m, ∃ c : ℕ, ∀ b, a b d m ≠ 0 → k b ≤ (c : ℤ)) ∧
      (∀ d m t, {b | k b = t ∧ a b d m ≠ 0}.Finite) ∧
      ∀ b d m, a b d m ≠ 0 →
        w b - 2 * k b = (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
          (masterEffectiveOrdinaryCoordinate X I r hr codimension g d).val +
            m.sum (fun j n => (n : ℤ) * bulkWeight j) ∧
        (Odd (label b) ↔ Odd (m.sum (fun j n => (n : ℤ) * bulkWeight j))) := by
  intro W F FZ DW BW BZ MW HZ φZ bulkWeight k label w
  classical
  let : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X Master[X,I] := g.action
  let : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ F := complexPoint_continuousSMul Master[X,I]
  obtain ⟨f, hf⟩ := masterEquivariantJFunction_exists X I r hr codimension g frame
  choose e he using fun (d : DW) (m : MW) =>
    exists_centerInverseLambdaExpansion FZ (masterBorelRestrictionHom X.over I g (f d m)).2.1
  refine ⟨f, e, hf, he, ?_⟩
  intro a
  refine ⟨centerDescendantInputCoefficient_zero_zero X I r hr codimension g ω frame φ degree hφ
    f hf e he, centerDescendantInputCoefficient_bounded φZ e,
    centerDescendantInputCoefficient_finite φZ e, ?_⟩
  intro b d m ha
  have hw : w b - 2 * k b = novikovCurveDegree W d +
      m.sum (fun j n => (n : ℤ) * bulkWeight j) :=
    centerDescendantInputCoefficient_inputWeight_eq X I r hr codimension g ω frame φ degree hφ
      f hf e he b d m ha
  constructor
  · rw [hw, masterEffectiveOrdinaryCoordinate_degree X I r hr codimension g d]
  · have hev : Even (novikovCurveDegree W d) :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
        W.over (TopologicalSpace.dim W.over.left) d
    obtain ⟨u, hu⟩ := hev
    unfold w at hw
    rw [Int.odd_iff, Int.odd_iff]
    omega

end HodgeAtoms
