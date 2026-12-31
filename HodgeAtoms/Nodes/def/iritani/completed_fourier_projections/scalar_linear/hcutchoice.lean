module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Every ordinary exponent and bulk monomial admit a cutoff exceeding their
effective energy and bounding the monomial. -/
@[blueprint "HodgeAtoms.completedFourierProjections_scalar_linear_hcutchoice"]
theorem completedFourierProjections_scalar_linear_hcutchoice
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    ∀ (l : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
      (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      ∃ cut : ℕ,
        masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω l <
            (cut : ℝ) ∧
          m.sum (fun _ a => a) < cut ∧ ∀ j ∈ m.support, j.2 < cut := by
  intro l m
  obtain ⟨N1, hN1⟩ := exists_nat_gt (masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω l)
  obtain ⟨Ns, hNs⟩ : ∃ Ns : ℕ, ∀ j ∈ m.support, j.2 ≤ Ns :=
    ⟨∑ j ∈ m.support, j.2, fun j hj =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj⟩
  refine ⟨max (max N1 (m.sum (fun _ a => a) + 1)) (Ns + 1), ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le hN1 ?_
    exact_mod_cast (by omega : N1 ≤ max (max N1 (m.sum (fun _ a => a) + 1)) (Ns + 1))
  · have hle : m.sum (fun _ a => a) + 1 ≤
        max (max N1 (m.sum (fun _ a => a) + 1)) (Ns + 1) :=
      (by omega : m.sum (fun _ a => a) + 1 ≤
        max (max N1 (m.sum (fun _ a => a) + 1)) (Ns + 1))
    omega
  · intro j hj
    have hle2 : Ns + 1 ≤ max (max N1 (m.sum (fun _ a => a) + 1)) (Ns + 1) :=
      Nat.le_max_right _ _
    have hj2 := hNs j hj
    omega

end HodgeAtoms
