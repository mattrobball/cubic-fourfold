module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The underlying class of the pushforward of an effective curve class along a closed
immersion is its proper numerical pushforward. -/
theorem numericalInclusionPushforward_coe
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hbase : i ≫ Y.structureMap = Z.structureMap)
    (c : effectiveNumericalCurveClasses Z.structureMap) :
    (numericalInclusionPushforward i hbase c).1 =
      properNumericalCurvePushforward i hbase c.1 := by
  rfl

/-- The target completion of the coefficient rings is the cone-bulk completion over the
master curve monoid for any weight given by the ample curve energy. -/
theorem blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (d : {a : ℕ // 0 < a} → ℕ)
    (wt : (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1 →+ ℝ)
    (hwt : ∀ q, 0 ≤ wt q)
    (hample : IsBlowupAmpleCurveWeight R X I r hr hcodim model g ω wt) :
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let laur := blowupLaurent R (r : ℤ)
    blowupTargetCompletion R X I r hr hcodim model g ω d =
      ⟨lat.2.1.1, lat.1.2.2.2.comp lat.2.1.1.subtype, wt,
        @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
          lat.2.1.1 inferInstance (lat.1.2.2.2.comp lat.2.1.1.subtype) wt hwt d⟩ := by
  intro lat laur
  classical
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  have hpr1 : IsProper (fst X Pline[S[K]]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  have hphiHat : IsProper C[X,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X,I].blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  have hinj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective R X I r hr hcodim model g
  let e : MW ≃+ lat.2.1.1 := AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hinj
  have hwt_eq : wt = (blowupTargetCompletion R X I r hr hcodim model g ω d).2.2.1 := by
    ext q
    have hq : lat.1.2.1 (e.symm q).1 = q.1 := congrArg Subtype.val (e.apply_symm_apply q)
    exact hample (e.symm q) q hq
  subst hwt_eq
  rfl

/-- The Laurent ring of the blowup coefficient rings is the graded Laurent completion in the
codimension-dependent degree. -/
theorem blowupLaurent_eq_laurentGradedCompletion (R : Type) [CommRing R] (r : ℤ)
    (h2 : (0 : ℤ) < 2) (hneg : (if Even r then (-2 : ℤ) else -1) < 0) :
    blowupLaurent R r =
      laurentGradedCompletion R 2 h2 (if Even r then (-2 : ℤ) else -1) hneg := by
  delta blowupLaurent
  rfl

end HodgeAtoms.BlowupCoefficientRings
