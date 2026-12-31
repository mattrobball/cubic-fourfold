module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_api.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (gKir : degenerationGeometry X.over I
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp)
  (d : {a : ℕ // 0 < a} → ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- On single Novikov coefficients the extended pairing is the source equivariant Poincaré
pairing: `⟨α Q^β z^k, α' Q^β' z^l⟩ = ⟨α, α'⟩_{W,T} Q^(β + β') z^(k + l)`. -/
@[blueprint "master_loop_pairing_monomial"]
theorem masterLoopPoincarePairing_monomial (β β' : masterEffectiveMonoid X I) (k l : ℤ)
    (α α' : MasterCohomology X I gKir) :
    masterLoopPoincarePairing X I r hr hcodim gKir ω d
        (masterLoopMonomial X I r hr hcodim gKir ω d β k α)
        (masterLoopMonomial X I r hr hcodim gKir ω d β' l α') =
      masterScalarMonomial X I r hr hcodim gKir ω d (β + β') (k + l)
        (masterSourcePairing X I r hr hcodim gKir α α') := by
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom := by
    rw [masterTargetDimension_eq X I]
    exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
  let hStage := masterTarget_borelStage_dimension X I r hr hcodim gKir
  rw [masterLoopPoincarePairing_eq_convolution X I r hr hcodim gKir ω d,
    masterLoopMonomial_eq X I r hr hcodim gKir ω d,
    masterLoopMonomial_eq X I r hr hcodim gKir ω d,
    masterScalarMonomial_eq X I r hr hcodim gKir ω d,
    masterSourcePairing_eq_borel X I r hr hcodim gKir]
  simp only [LinearMap.comp_apply]
  rw [completedLaurentNovikovConvolution_monomial]
  congr 1
  exact completedBorelBilinear_constant d (borelPoincarePairing (masterTargetDimension X I) hStage)
    (-(2 * masterTargetDimension X I))
    (borelPoincarePairing_shiftsDegree (masterTargetDimension X I) hStage) α α'

end HodgeAtoms
