module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion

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

/-- A homomorphism to a torsion-free group kills every element of finite additive order. -/
private theorem mem_ker_of_nsmul_eq_zero {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    [NoZeroSMulDivisors ℕ M] (f : A →+ M) (b : A) (n : ℕ) (hn : n ≠ 0) (h : n • b = 0) :
    b ∈ f.ker := by
  rw [AddMonoidHom.mem_ker]
  have h0 : n • f b = 0 := by rw [← map_nsmul, h, map_zero]
  exact (smul_eq_zero.mp h0).resolve_left hn

set_option cleanup.letToHave false in
/-- The Kronecker evaluation of a degree-two Borel class vanishes on the equivariant
numerical kernel: the equivariant divisor pairings detect every degree-two class on the
Borel-generated curve subgroup. -/
@[blueprint "master_numerical_pairing_kernel"]
theorem masterNumericalPairingKernel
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
      K ≤ (((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        B ℂ 2 ξ).hom.toAddMonoidHom).comp
          ((integralToComplexHomology B 2).comp H.subtype)).ker := by
  have hleaf := masterNumericalPairingKernel_kernelTorsion X I r hr hcodim g
  intro W B H K ξ β hβ
  obtain ⟨n, hn, hnβ⟩ := hleaf β hβ
  exact mem_ker_of_nsmul_eq_zero _ β n hn hnβ

end HodgeAtoms
