module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel_torsion

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

/-- Two integral Borel classes with equal pullbacks along the Borel fibre inclusion have
equal integral Kronecker evaluations on every class in the equivariant divisor pairing
kernel, in the master-blowup setting. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_evaluation_fibre_eq"]
theorem masterNumericalPairingKernel_kernelTorsionEvaluation_fibreEq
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
    ∀ β : H, β ∈ K → ∀ a b : B.integralCohomology 2,
      TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 a =
        TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b →
      B.integralKronecker 2 a β.1 = B.integralKronecker 2 b β.1 := by
  intro W B H K β hβ a b hab
  letI : ModObj (Grp.X Ttor) W := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  have hmk : QuotientAddGroup.mk β = 0 := (QuotientAddGroup.eq_zero_iff β).mpr hβ
  have hweight : weightOnePairing g (QuotientAddGroup.mk β) = 0 := by
    rw [hmk]
    exact map_zero _
  have hfib := (masterWeightOneKernelOrdinary X I r hr hcodim g β).mp hweight
  have hfib' : β ∈ AddSubgroup.closure
      { h : H | ∃ (C : Over Base) (_ : SmoothOfRelativeDimension 1 C.hom)
          (_ : IsProjective C.hom) (_ : ConnectedSpace C.left) (f : C ⟶ W),
        (h.1 : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation (ComplexPoint W) 2) 2)) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom (Point.continuousMap f) ≫ borelFibreInclusion (ComplexPoint W) 2)).hom
              (Classical.choose (integral_complex_fundamental_class 1 C)) } := hfib
  clear hmk hweight hβ hfib
  induction hfib' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hs, hp, hc, f, hfx⟩ := hx
    haveI := hs
    haveI := hp
    haveI := hc
    have step : ∀ c : B.integralCohomology 2, B.integralKronecker 2 c x.1 =
        (TopCat.of (ComplexPoint C)).integralKronecker 2
          (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) 2
            (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 c))
          (Classical.choose (integral_complex_fundamental_class 1 C)) := by
      intro c
      have hnat := TopCat.integralKronecker_naturality
        (TopCat.ofHom (Point.continuousMap f) ≫ borelFibreInclusion (ComplexPoint W) 2) 2 c
        (Classical.choose (integral_complex_fundamental_class 1 C))
      rw [TopCat.singularCohomologyMap_comp_apply] at hnat
      rw [hfx]
      exact hnat.symm
    rw [step a, step b, hab]
  | zero => simp
  | add x y _ _ ihx ihy => simp only [AddSubgroup.coe_add, map_add, ihx, ihy]
  | neg x _ ihx => simp only [AddSubgroup.coe_neg, map_neg, ihx]

end HodgeAtoms
