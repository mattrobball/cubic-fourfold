module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import TauCeti.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Set.Finite.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- For a master blowup datum over ℂ and any finite linearly ordered type `K`, there is an
additive energy functional on `(N₁(X) × ℤ³) × (K →₀ ℕ)` that is nonnegative on the effective
curve monoid, strictly positive away from zero, and has finite sublevel sets. -/
theorem slice_bulk_positive_energy
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (K : Type) [LinearOrder K] [Fintype K] :
    ∃ ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ,
      (∀ l m, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
        0 ≤ ρ (l, m)) ∧
      (∀ l m, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
        (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m)) ∧
      (∀ B : ℝ, {q : (N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ) |
        q.1 ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
          ρ q ≤ B}.Finite) := by
  classical
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  obtain ⟨E, hEapply, hEnonneg, hEfin, -⟩ :=
    masterEffectiveEnergy_exists_extension X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  let bulkWeight : (K →₀ ℕ) →+ ℝ :=
    { toFun := fun m => ((Finsupp.degree m : ℕ) : ℝ)
      map_zero' := by simp
      map_add' := fun m n => by
        change ((Finsupp.degree (m + n) : ℕ) : ℝ) =
          ((Finsupp.degree m : ℕ) : ℝ) + ((Finsupp.degree n : ℕ) : ℝ)
        rw [show (Finsupp.degree (m + n) : ℕ) = Finsupp.degree m + Finsupp.degree n from
          map_add (Finsupp.degree : (K →₀ ℕ) →+ ℕ) m n, Nat.cast_add] }
  let ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ :=
    { toFun := fun q => E q.1 + bulkWeight q.2
      map_zero' := by simp
      map_add' := fun a b => by
        change E (a.1 + b.1) + bulkWeight (a.2 + b.2) =
          (E a.1 + bulkWeight a.2) + (E b.1 + bulkWeight b.2)
        rw [map_add, map_add]; ring }
  have hEpos_of_ne : ∀ l, l ∈ Wdeg → l ≠ 0 → 0 < E l := fun l hl hl0 => by
    change 0 < E (⟨l, hl⟩ : Wdeg).val
    rw [hEapply ⟨l, hl⟩]
    exact he_pos.1 ⟨l, hl⟩ (fun h => hl0 (congrArg Subtype.val h))
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro l m hl
    exact add_nonneg (hEnonneg l hl) (Nat.cast_nonneg _)
  · intro l m hl hne
    change 0 < E l + ((Finsupp.degree m : ℕ) : ℝ)
    by_cases hl0 : l = 0
    · have hm0 : m ≠ 0 := hne.resolve_left (not_not.mpr hl0)
      have hdp : 0 < (Finsupp.degree m : ℕ) :=
        Nat.pos_of_ne_zero fun h => hm0 ((Finsupp.degree_eq_zero_iff m).mp h)
      have hdpR : (0 : ℝ) < ((Finsupp.degree m : ℕ) : ℝ) := by exact_mod_cast hdp
      rw [hl0, map_zero, zero_add]; exact hdpR
    · have := hEpos_of_ne l hl hl0
      have hnn : (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  · intro B
    have hbulkFin : {m : K →₀ ℕ | bulkWeight m ≤ B}.Finite := by
      have hfin : (Set.univ : Set {m : K →₀ ℕ // m.degree ≤ Nat.floor B}).Finite :=
        Set.finite_univ
      refine (hfin.image (Subtype.val :
        {m : K →₀ ℕ // m.degree ≤ Nat.floor B} → K →₀ ℕ)).subset fun m hm => ?_
      have hm' : ((Finsupp.degree m : ℕ) : ℝ) ≤ B := hm
      exact ⟨⟨m, Nat.le_floor hm'⟩, Set.mem_univ _, rfl⟩
    refine ((hEfin (B + 1)).prod hbulkFin).subset fun q hq => ?_
    have hEnn := hEnonneg q.1 hq.1
    have hBnn : (0 : ℝ) ≤ bulkWeight q.2 := Nat.cast_nonneg _
    have hle : E q.1 + bulkWeight q.2 ≤ B := hq.2
    exact Set.mem_prod.mpr ⟨⟨hq.1, by linarith⟩, by change bulkWeight q.2 ≤ B; linarith⟩

end HodgeAtoms
