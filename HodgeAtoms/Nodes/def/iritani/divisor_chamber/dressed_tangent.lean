module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Classical MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

theorem masterFourierDressedSeries_masterBorelTangentCoefficient
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (one : Fin N),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (p : D → M → ((Fin N × ℕ) →₀ A)) (f : D → M → LocalizedBorelLoopCohomology F ℂ),
        MasterFourierDressedSeries X I g N b degree p f →
        ∀ d m, MasterBorelTangentCoefficient X I g d (f d m) := by
  classical
  dsimp only
  intro b degree one hb hdeg p f hf d m
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ)
      (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨ω, B, cor, hgeo, hexp⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree p f).mp hf
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  apply (masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient X I g d (f d m)).mpr
  apply (geometricBorelTangentCoefficient_iff (masterEquivariantTarget X I) d (f d m)).mpr
  exact ⟨ω, N, b, degree, B, cor, ⟨one, hb⟩, hdeg, hgeo, p, m, hexp d m⟩

end HodgeAtoms
