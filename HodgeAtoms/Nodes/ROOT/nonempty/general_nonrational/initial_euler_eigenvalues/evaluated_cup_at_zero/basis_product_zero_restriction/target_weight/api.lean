module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The completion package of the target is the one built from any curve weight that is the
ample curve energy: such a weight is determined. -/
theorem blowupTargetCompletion_eq_of_ampleWeight
    (X : Over S[ℂ]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (d : {a : ℕ // 0 < a} → ℕ)
    (wt : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1 →+ ℝ)
    (hwt : ∀ q, 0 ≤ wt q)
    (h : IsBlowupAmpleCurveWeight ℂ X I r hr hcodim model g ω wt) :
    blowupTargetCompletion (K := ℂ) ℂ X I r hr hcodim model g ω d =
      ⟨(equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1,
        (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.2.2.comp
          (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1.subtype,
        wt,
        @coneBulkGradedCompletion ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
          (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.2.2.1
          (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1 inferInstance
          ((equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.2.2.comp
            (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1.subtype)
          wt hwt d⟩ := by
  classical
  let XP1 : Over S[ℂ] := X ⊗ Pline[S[ℂ]]
  have hpr1 : IsProper (fst X Pline[S[ℂ]]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[ℂ]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[ℂ]])]
    infer_instance
  have hphiHat : IsProper C[X,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X,I].blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
  have hinj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X I r hr hcodim model g
  let eq : MW ≃+ lat.2.1.1 := AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hinj
  have hwteq : wt = ((ampleCurveEnergy w ω).comp MW.subtype).comp eq.symm.toAddMonoidHom := by
    refine DFunLike.ext _ _ fun q => ?_
    exact h (eq.symm q) q (congrArg Subtype.val (eq.apply_symm_apply q))
  subst hwteq
  rfl

end HodgeAtoms
