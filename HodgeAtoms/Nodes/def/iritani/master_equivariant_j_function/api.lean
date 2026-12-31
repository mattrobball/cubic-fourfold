module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import Mathlib.Algebra.Group.Equiv.Finite

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
/-- The defining equation of `MasterEquivariantJFunction`. -/
theorem masterEquivariantJFunction_def (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {N : ℕ}
    (frame : MasterEquivariantFrame X I g N)  :
    MasterEquivariantJFunction X I g frame =
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let h := masterBlowupStableMapTarget X I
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
        letI : Module (Polynomial ℂ) H :=
          Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
        Module.Basis (Fin N) (Polynomial ℂ) H → (Fin N → ℕ) →
          (effectiveNumericalCurveClasses V.structureMap → ((Fin N ×ₗ ℕ) →₀ ℕ) →
            LocalizedBorelLoopCohomology F ℂ) → Prop :=
      let F := ComplexPoint V.over
      let H := BorelCohomologyRing F ℂ
      letI : Module (Polynomial ℂ) H :=
        Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
      fun b degree f =>
        ∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
            (cor : effectiveNumericalCurveClasses V.structureMap → ℕ → List H →
              Module.Dual (Polynomial ℂ) H),
          GeometricBorelFundamentalSolutionInputs V B cor ∧
          let odd (a : Fin N ×ₗ ℕ) := decide (degree (ofLex a).1 % 2 = 1)
          let bulk (a : Fin N ×ₗ ℕ) : H :=
            ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
          ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m) (fun i : ℤ =>
            if i ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-i).toNat else 0)
    assemble Y frame.basis frame.degree := by
  rfl

end HodgeAtoms
