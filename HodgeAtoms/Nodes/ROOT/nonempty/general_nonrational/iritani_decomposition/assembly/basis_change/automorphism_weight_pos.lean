module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- An ample blowup curve weight is strictly positive on every nonzero effective class. -/
theorem isBlowupAmpleCurveWeight_pos
    {K : Type} [Field K] (R : Type) [Semiring R]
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
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (wt : (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1 →+ ℝ)
    (hample : IsBlowupAmpleCurveWeight R X I r hr hcodim model g ω wt) :
    ∀ q : (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1,
      q ≠ 0 → 0 < wt q := by
  let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  have hpr1 : IsProper (fst X Pline[S[K]]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  let C := masterBlowupCentre X I
  have hphiHat : IsProper C.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C.blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  have hinj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective R X I r hr hcodim model g
  let e : MW ≃+ lat.2.1.1 :=
    AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hinj
  intro q hq
  have hq_coord : lat.1.2.1 (e.symm q).1 = q.1 :=
    congrArg Subtype.val (e.apply_symm_apply q)
  have henergy : wt q = ampleCurveEnergy w ω (e.symm q).1 :=
    hample (e.symm q) q hq_coord
  have hm : e.symm q ≠ 0 := by
    intro hm
    apply hq
    exact e.symm.map_eq_zero_iff.mp hm
  rw [henergy]
  exact (ampleCurveEnergy_pos_and_finite w ω).1 (e.symm q) hm

end HodgeAtoms
