module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_fibre_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_ordinary_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_chern_comparison

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

/-- An element of the Borel-generated curve subgroup killed by all equivariant divisor pairings
is annihilated by every integral degree-two cohomology class under the integral Kronecker
pairing. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_evaluation"]
theorem masterNumericalPairingKernel_kernelTorsionEvaluation
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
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
    ∀ β : H, β ∈ K → ∀ a : B.integralCohomology 2,
      B.integralKronecker 2 a β.1 = 0 := by
  intro W B H K β hβ a
  letI : ModObj (Grp.X Ttor) W := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  have hgen := masterNumericalPairingKernel_kernelTorsionEvaluation_ordinaryGeneration
    X I r hr hcodim g
    ((TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2
      (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 a))
  have hex : ∃ b : B.integralCohomology 2,
      (TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2
          (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b) =
        (TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2
          (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 a) ∧
      B.integralKronecker 2 b β.1 = 0 := by
    refine AddSubgroup.closure_induction
      (p := fun x _ => ∃ b : B.integralCohomology 2,
        (TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2
            (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b) = x ∧
        B.integralKronecker 2 b β.1 = 0) ?mem ?zero ?add ?neg hgen
    case mem =>
      intro x hx
      obtain ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, hxeq⟩ := hx
      obtain ⟨b, hbR, hbC⟩ :=
        @masterNumericalPairingKernel_kernelTorsionEvaluation_chernComparison
          (ComplexPoint W) _ _ _ L h1 h2 h3 h4 h5 h6 ρ hρ1 hρ2 hρ3
      refine ⟨b, ?_, ?_⟩
      · rw [hbR, hxeq]
      · apply masterNumericalPairingKernel_kernelTorsionEvaluation_span
          (ComplexPoint W) H β hβ b
        rw [hbC]
        have hneg : ∀ (s : Set (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)) (c),
            c ∈ s → -c ∈ Submodule.span ℂ s :=
          fun s c hc => Submodule.neg_mem _ (Submodule.subset_span hc)
        exact hneg _ _ ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, rfl⟩
    case zero =>
      refine ⟨0, ?_, ?_⟩ <;> simp
    case add =>
      rintro x y _ _ ⟨bx, hrx, hpx⟩ ⟨bz, hry, hpy⟩
      refine ⟨bx + bz, ?_, ?_⟩
      · simp only [map_add, hrx, hry]
      · simp only [map_add, LinearMap.add_apply, hpx, hpy, add_zero]
    case neg =>
      rintro x _ ⟨bx, hrx, hpx⟩
      refine ⟨-bx, ?_, ?_⟩
      · simp only [map_neg, hrx]
      · simp only [map_neg, LinearMap.neg_apply, hpx, neg_zero]
  obtain ⟨b, hbR, hb0⟩ := hex
  have hfib : TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 a =
      TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b :=
    ((TopCat.of (ComplexPoint W)).integralCohomologyEquiv 2).injective hbR.symm
  have heq := masterNumericalPairingKernel_kernelTorsionEvaluation_fibreEq
    X I r hr hcodim g β hβ a b hfib
  exact heq.trans hb0

end HodgeAtoms
