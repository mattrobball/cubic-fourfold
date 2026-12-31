module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.master_blowup_stable_map_target
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Order.Completion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I


/-- Mark a simultaneous rational representative of M_W(θ)p by its Laurent
expansion at infinity in every numerical degree and every bulk monomial. -/
@[blueprint "master_fourier_dressed_series"]
def MasterFourierDressedSeries (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    Module.Basis (Fin N) A H → (Fin N → ℕ) →
      (D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A)) →
      (D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ) → Prop := by
  letI : IsProjective (W[X.over,I]).hom := (private_decl% (masterBlowupStableMapTarget X I)).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let h := private_decl% (masterBlowupStableMapTarget X I)
  let Y : SmoothProjectiveComplexVariety := {
    scheme := (W[X.over,I]).left, structureMap := (W[X.over,I]).hom
    isIntegral := h.1, smooth := h.2.1, projective := h.2.2 }
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
    show ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W[X.over,I] from
      Mod.scalarRestriction (character ≫ cocharacter).hom.hom W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    (inferInstance : MulAction ℂˣ (ComplexPoint W[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
    (inferInstance : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]))

  let assemble (V : SmoothProjectiveComplexVariety)
      [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over]
      [MulAction ℂˣ (ComplexPoint V.over)] [ContinuousSMul ℂˣ (ComplexPoint V.over)] :
      let F := ComplexPoint V.over
      let H := BorelCohomologyRing F ℂ
      let A := Polynomial ℂ
      let D := effectiveNumericalCurveClasses V.structureMap
      letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
      Module.Basis (Fin N) A H → (Fin N → ℕ) →
        (D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A)) →
        (D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ) → Prop := by
    let F := ComplexPoint V.over
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    let D := effectiveNumericalCurveClasses V.structureMap
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    exact fun b degree p f =>
      ∃ (ω : AmpleRealDivisorClass V.scheme) (B : H ≃ₗ[A] Module.Dual A H)
          (cor : D → ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs V B cor ∧
        letI := effectiveCurveAntidiagonal V.structureMap ω
        let odd (a : Fin N) := decide (degree a % 2 = 1)
        let bulk (a : Fin N ×ₗ ℕ) : H := ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1
        ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
          (fundamentalSolutionTangentCoefficient B bulk (fun a => odd (ofLex a).1) cor b odd p d m)
  exact assemble Y

end HodgeAtoms
