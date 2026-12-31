module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import Mathlib.Order.CompleteLattice.PiLex

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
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

open scoped Classical in
/-- The two raw divisor images of the same master J-function have chamber support. -/
theorem masterFourierImages_chamber_support
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∀ f : D → M → LocalizedBorelLoopCohomology F ℂ,
      MasterEquivariantJFunction X I g frame f →
      ∀ bx bt cz, MasterFourierImages X I r hr codimension g M f bx bt cz →
        (∀ l, l ∉ lat.2.1.2.1 → ∀ m z, bx l m z = 0) ∧
        (∀ l, l ∉ lat.2.1.2.2 → ∀ m z, bt l m z = 0) := by
  classical
  dsimp only
  intro f hf bx bt cz hi
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let F := ComplexPoint W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let M := (Fin N ×ₗ ℕ) →₀ ℕ
  let bulk (a : Fin N ×ₗ ℕ) : BorelCohomologyRing F ℂ :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let odd (a : Fin N ×ₗ ℕ) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  rw [masterEquivariantJFunction_def X I g frame] at hf
  dsimp only at hf
  obtain ⟨B, cor, hgeo, hexp⟩ := hf
  let B' : BorelCohomologyRing F ℂ ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ)
      (BorelCohomologyRing F ℂ) := B
  let cor' : D → ℕ → List (BorelCohomologyRing F ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ) := cor
  have hamp := (masterBlowup_exists_ample X.over I).2
  rw [← masterBlowup_left] at hamp
  obtain ⟨ω⟩ := hamp
  have hall := discreteFourierSupport X I r hr codimension g ω B cor hgeo bulk odd 1 false
  have hcoeff (d : D) (m : M) : BorelLoopExpansionAtInfinity F ℂ (f d m) (fun i : ℤ =>
      if i = 0 then genusZeroFundamentalSolution B' bulk odd cor' 1 false d m 0
      else if i < 0 then genusZeroFundamentalSolution B' bulk odd cor' 1 false d m (-i).toNat
      else 0) := by
    have he : (fun i : ℤ =>
        if i = 0 then genusZeroFundamentalSolution B' bulk odd cor' 1 false d m 0
        else if i < 0 then genusZeroFundamentalSolution B' bulk odd cor' 1 false d m (-i).toNat
        else 0) = (fun i : ℤ =>
        if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0) := by
      funext i
      rcases lt_trichotomy i 0 with h | h | h
      · simp [h, h.le, h.ne, fundamentalSolutionUnitEqJ]
      · simp [h, fundamentalSolutionUnitEqJ]
      · simp [h.ne', not_le.mpr h, not_lt.mpr h.le]
    rw [he]
    exact hexp d m
  rw [masterFourierImages_def] at hi
  dsimp only at hi
  obtain ⟨exc, hexc, hx, ht, _⟩ := hi
  obtain ⟨ux, vx, hux, hvx, hsx⟩ :=
    (fixedDivisorFourierImage_def (ComplexPoint X.over) _ _ true 0 _ _ bx).mp hx
  obtain ⟨ut, vt, hut, hvt, hst⟩ :=
    (fixedDivisorFourierImage_def (ComplexPoint Bl[X.over,I]) _ _ false exc _ _ bt).mp ht
  constructor
  · intro l hl m z
    rw [(hsx l m z).2]
    apply finsum_eq_zero_of_forall_eq_zero
    rintro ⟨d,k⟩
    split
    next he =>
      by_contra h
      apply hl
      rw [← he]
      exact (hall.1 ux hux).2.1 d k ⟨m, vx d m k, ⟨f d m, hcoeff d m, hvx d m k⟩, z, h⟩
    next => rfl
  · intro l hl m z
    rw [(hst l m z).2]
    apply finsum_eq_zero_of_forall_eq_zero
    rintro ⟨d,k⟩
    split
    next he =>
      by_contra h
      apply hl
      rw [← he]
      exact (hall.2 exc hexc ut hut).2.1 d k ⟨m, vt d m k, ⟨f d m, hcoeff d m, hvt d m k⟩, z, h⟩
    next => rfl

end HodgeAtoms
