module

public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- The second (numerical-class) component of `qrrTwistedCorrelator` is the sum of its first
(fixed-class) components over the finitely many represented homology classes of the numerical
class; applied to insertions, it is the sum of their applications. -/
theorem qrrTwistedCorrelator_snd_apply_eq_sum (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap)
    (a : Fin m → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (k : Fin m → ℕ) :
    (qrrTwistedCorrelator F W hW V m k).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrTwistedCorrelator F W hW V m k).1 β a := by
  have hmap : (qrrTwistedCorrelator F W hW V m k).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrTwistedCorrelator F W hW V m k).1 β :=
    rfl
  rw [hmap]
  simp only [FunLike.coe_sum, Finset.sum_apply]

/-- The fixed-class twisted correlator vanishes when the genus-zero virtual dimension is
smaller than the total psi power `∑ i, b i`: then `D - ∑ i, b i` is negative, the sum over
`j` reduces to `j = 0`, and the cycle class total at the negative degree `D - ∑ i, b i` is
zero. -/
theorem qrrTwistedCorrelator_fst_eq_zero_of_lt_sum (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (h : Stack.gwVirtualDimension F n β < ∑ i, (b i : ℤ)) :
    (qrrTwistedCorrelator F W hW V n b).1 β a = 0 := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have hneg : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) < 0 := by omega
  have htoNat : (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat = 0 :=
    Int.toNat_eq_zero.mpr hneg.le
  have hneg' : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ) < 0 := by
    omega
  have hmap : ∀ {k : ℤ}, k < 0 →
      ∀ z : TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over n).left k),
        projectiveCycleClassTotal (schemePower F.over n) k z = 0 := by
    intro k hk z
    obtain ⟨t, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    simp [projectiveCycleClassTotal]
  have hproj : projectiveCycleClassTotal (schemePower F.over n)
      (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ))
      (qrrTwistedEvaluationCycle F W hW V n β b 0) = 0 :=
    hmap hneg' _
  show ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
      (Polynomial.monomial j).comp
        ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
          (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
          (qrrTwistedEvaluationCycle F W hW V n β b j))).comp
          (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a = 0
  rw [htoNat, Finset.range_one, Finset.sum_singleton]
  simp only [MultilinearMap.compMultilinearMap_apply, hproj]
  simp

end HodgeAtoms
