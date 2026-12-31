module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_lift
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
set_option quotPrecheck false in
local notation "Cen[" X "," I "]" => masterBlowupCentre X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

set_option cleanup.letToHave false in
/-- Degree-two equivariant cohomology evaluates on numerical curve classes of the master space. -/
@[blueprint "master_equivariant_numerical_pairing"]
theorem masterEquivariantNumericalPairing
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X Ttor) W := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    let B := borelApproximation (ComplexPoint W) 2
    let H := borelGeneratedCurveSubgroup W
    let K := equivariantDivisorPairingKernel (ComplexPoint W) H
    ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      ∃ χ : EquivariantNumericalCurveGroup W →+ ℂ, ∀ β : H,
        χ (QuotientAddGroup.mk' K β) =
          (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            B ℂ 2 ξ).hom (integralToComplexHomology B 2 β.val) := by
  intro W B H K ξ
  letI : ModObj (Grp.X Ttor) W := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  have hK := masterNumericalPairingKernel X I r hr hcodim g ξ
  obtain ⟨χ, hχ⟩ := masterNumericalPairingLift W _ hK
  refine ⟨χ, fun β => ?_⟩
  exact hχ β

end HodgeAtoms
