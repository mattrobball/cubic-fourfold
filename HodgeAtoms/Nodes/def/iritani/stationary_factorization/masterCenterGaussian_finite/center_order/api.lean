module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.degree

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.weights.api

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.order.api
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.dual
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.euler.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)) n))
    (deg : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)

local notation "Z" => PSigma.fst (masterCenterNormalData X I r hr hcodim)
local notation "Vcen" => masterCenterNormalWeightFamily X I r hr hcodim gKir
local notation "ψ" => φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Z))))
local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "ρ" => (fun d : D => Prod.snd (Prod.snd (Prod.snd
  (masterFourierNovikovExponents X I r hr hcodim gKir)) d))

/-- At the master center the upper bound is the sum of the lambda powers
of the insertions minus the Fourier Novikov exponent. -/
theorem masterCenterTwistedBigJ_above (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))
    (d : D) (m : ↥U →₀ ℕ) (k p : ℤ)
    (hp : (m.embDomain (Function.Embedding.subtype _)).sum
      (fun u n => (n : ℤ) * (ofLex (ofLex u).2).2) - ρ d < p) :
    (masterCenterTwistedBigJ X I r hr hcodim gKir φ deg hφ d
      (m.embDomain (Function.Embedding.subtype _)) k).coeff p = 0 := by
  obtain ⟨hm,hplus⟩ := masterCenterNormalWeightFamily_iso_normal_and_trivial X I r hr hcodim gKir
  have hdeg := center_normal_degrees_of_iso X I r hr hcodim gKir hm hplus
  have hz (v : ({-1,1} : Finset ℤ)) (hv : v ≠ ⟨-1,by decide⟩) :
      bundleFirstChernDegree Z (Vcen v) d = 0 := by
    have he : v = ⟨1,by decide⟩ := by
      apply Subtype.ext
      exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp v.2).resolve_left
        (fun h => hv (Subtype.ext h))))
    rw [he]
    exact (hdeg d).2
  let _ : Module ℚ (CohomologyRing Z) := Module.compHom _ (algebraMap ℚ ℂ)
  have hW : 0 ∉ ({-1,1} : Finset ℤ) := by decide
  let R := ∏ α : ({-1,1} : Finset ℤ), equivariantEulerFactor α (-(bundleRank Z (Vcen α) : ℤ))
  rw [Finsupp.sum_embDomain] at hp
  refine centerTwistedBigJ_above ψ deg (dualVectors Z ψ)
    (gradedBundleEquivariantEulerClass Z {-1,1} Vcen)
    (fun n β a b => (inverseEulerTwistedCorrelator Z {-1,1} hW Vcen n b).2 β a)
    R (ρ d) d ?_ ?_ ?_ U m k p hp
  · intro hd
    dsimp only
    rw [← (hdeg d).1, hd, map_zero]
  · intro n a b
    refine ⟨twistedCorrelators Z hW Vcen n d a b, ?_⟩
    have hshift := eulerNormalizationWeight_neg_one Z hW Vcen d ⟨-1,by decide⟩ rfl hz
    rw [(hdeg d).1] at hshift
    rw [inverseEulerTwistedCorrelator_eq_qrr Z {-1,1} hW Vcen,
      eulerNormalizationTwistedCorrelator_scaling, hshift]
  · intro b i
    exact ⟨_, normalized_euler_dual_coord Z hW Vcen _ _ (dualVectors Z ψ i) ((ψ).coord b)
      (normalized_graded_euler Z hW Vcen)⟩

end HodgeAtoms
