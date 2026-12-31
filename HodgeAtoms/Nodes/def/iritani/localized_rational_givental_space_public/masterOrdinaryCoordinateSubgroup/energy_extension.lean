module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The master effective energy of an ample class on the blowup extends to an additive energy
homomorphism on the whole coordinate lattice (by forgetting the third lattice coordinate),
agreeing with the effective energy on `Q_W`, nonnegative there with finite sublevel sets, and
positive on the exceptional fibre class `(0, ![0, 1, 0])`. -/
@[blueprint "master_effective_energy_extension"]
theorem masterEffectiveEnergy_exists_extension
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ G : Grp (Over S), ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp) :
    ∃ E : (N₁[X] × (Fin 3 → ℤ)) →+ ℝ,
      (∀ q : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1, E q.val =
        masterEffectiveEnergy X I r hr hcodim g
          (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω q) ∧
      (∀ q ∈ (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1, 0 ≤ E q) ∧
      (∀ t : ℝ, {q : N₁[X] × (Fin 3 → ℤ) |
        q ∈ (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1 ∧ E q < t}.Finite) ∧
      0 < E (0, ![0, 1, 0]) := by
  classical
  have hcoord := masterOrdinaryCurveCoord_surjective X I r hr hcodim model g
  let proj : (N₁[X] × (Fin 3 → ℤ)) →+ masterOrdinaryCoordinateSubgroup N₁[X] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), by
        show ((v.1, ![v.2 0, v.2 1, 0]) : N₁[X] × (Fin 3 → ℤ)).2 2 = 0
        rfl⟩
      map_zero' := by
        apply Subtype.ext
        show ((0, ![0, 0, 0]) : N₁[X] × (Fin 3 → ℤ)) = 0
        refine Prod.ext ?_ ?_
        · rfl
        · funext k; fin_cases k <;> simp
      map_add' := by
        intro u v
        apply Subtype.ext
        show ((u.1 + v.1, ![(u + v).2 0, (u + v).2 1, 0]) : N₁[X] × (Fin 3 → ℤ)) =
          (u.1, ![u.2 0, u.2 1, 0]) + (v.1, ![v.2 0, v.2 1, 0])
        refine Prod.ext ?_ ?_
        · rfl
        · funext k; fin_cases k <;> rfl }
  let E : (N₁[X] × (Fin 3 → ℤ)) →+ ℝ :=
    (masterOrdinaryEnergy X I r hr hcodim g hcoord ω).comp proj
  have hEapply : ∀ q : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1, E q.val =
      masterEffectiveEnergy X I r hr hcodim g hcoord ω q := by
    intro q
    have hq0 : q.val.2 2 = 0 := by
      obtain ⟨δ, -, hδ⟩ := q.2
      rw [← hδ]
      rfl
    have h1 : E q.val = masterOrdinaryEnergy X I r hr hcodim g hcoord ω (proj q.val) := rfl
    rw [h1, masterEffectiveEnergy_eq_masterOrdinaryEnergy X I r hr hcodim g hcoord ω q]
    congr 1
    apply Subtype.ext
    rw [masterEffectiveToOrdinary_val X I r hr hcodim g q]
    show ((q.val.1, ![q.val.2 0, q.val.2 1, 0]) : N₁[X] × (Fin 3 → ℤ)) = q.val
    refine Prod.ext ?_ ?_
    · rfl
    · funext k; fin_cases k <;> simp [hq0]
  obtain ⟨hposE, hfinE⟩ := masterEffectiveEnergy_pos_and_finite X I r hr hcodim model g ω
  refine ⟨E, hEapply, ?_, ?_, ?_⟩
  · intro q hq
    rw [hEapply ⟨q, hq⟩]
    by_cases h0 : (⟨q, hq⟩ :
        (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1) = 0
    · rw [h0]
      exact (map_zero _).ge
    · exact (hposE _ h0).le
  · intro t
    have hset : {q : N₁[X] × (Fin 3 → ℤ) |
        q ∈ (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1 ∧ E q < t} =
        Subtype.val '' {β : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1 |
          masterEffectiveEnergy X I r hr hcodim g hcoord ω β < t} := by
      ext q
      constructor
      · rintro ⟨hq, hl⟩
        exact ⟨⟨q, hq⟩, by rwa [hEapply ⟨q, hq⟩] at hl, rfl⟩
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨β.property, hEapply β ▸ hβ⟩
    rw [hset]
    exact Set.Finite.image _ (hfinE t)
  · have hyQ : (0, ![0, 1, 0]) ∈
        (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1 :=
      (HodgeAtoms.BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X I r hr hcodim model g).2
    rw [hEapply ⟨(0, ![0, 1, 0]), hyQ⟩]
    refine hposE _ fun h => ?_
    have h2 := congrFun (congrArg Prod.snd (congrArg Subtype.val h)) 1
    simp at h2

end HodgeAtoms
