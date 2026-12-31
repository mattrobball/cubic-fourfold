module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

variable (X : Over S[ℂ]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (I : X.left.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  {model model' : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]]}
  (g : degenerationGeometry X I model) (g' : degenerationGeometry X I model')
  (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)

/-- The ample curve energy defines a nonnegative weight on the master curve monoid. -/
theorem exists_isBlowupAmpleCurveWeight :
    ∃ wt : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1 →+ ℝ,
      (∀ q, 0 ≤ wt q) ∧ IsBlowupAmpleCurveWeight ℂ X I r hr hcodim model g ω wt := by
  classical
  let XP1 : Over S[ℂ] := X ⊗ Pline[S[ℂ]]
  have hpr1 : IsProper (fst X Pline[S[ℂ]]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[ℂ]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[ℂ]])]
    infer_instance
  have hphiHat : IsProper (masterBlowupCentre X I).blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := (masterBlowupCentre X I).blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
  have hinj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X I r hr hcodim model g
  let eq : MW ≃+ lat.2.1.1 := AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hinj
  refine ⟨((ampleCurveEnergy w ω).comp MW.subtype).comp eq.symm.toAddMonoidHom, fun q => ?_, ?_⟩
  · change 0 ≤ ampleCurveEnergy w ω (eq.symm q).1
    by_cases h : eq.symm q = 0
    · rw [h]
      exact (map_zero (ampleCurveEnergy w ω)).ge
    · exact ((ampleCurveEnergy_pos_and_finite w ω).1 _ h).le
  · intro m q hmq
    have h : eq.symm q = m := by
      rw [AddEquiv.symm_apply_eq]
      exact Subtype.ext hmq.symm
    change ampleCurveEnergy w ω (eq.symm q).1 = _
    rw [h]

variable {X I r hr hcodim g g' ω}

/-- The ample curve weights for two geometries with the same curve coordinates agree. -/
theorem IsBlowupAmpleCurveWeight.apply_eq
    {wt : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1 →+ ℝ}
    {wt' : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model' g').2.1.1 →+ ℝ}
    (h : IsBlowupAmpleCurveWeight ℂ X I r hr hcodim model g ω wt)
    (h' : IsBlowupAmpleCurveWeight ℂ X I r hr hcodim model' g' ω wt')
    (hc : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.1 =
      (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model' g').1.2.1)
    (q : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1)
    (q' : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model' g').2.1.1)
    (hq : q.1 = q'.1) : wt q = wt' q' := by
  obtain ⟨m, hm, hmq⟩ := q.2
  refine (h ⟨m, hm⟩ q hmq).trans (h' ⟨m, hm⟩ q' ?_).symm
  exact (DFunLike.congr_fun hc m).symm.trans (hmq.trans hq)

end HodgeAtoms
