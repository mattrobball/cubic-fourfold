module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.equivariant_givental_cone_tangent_space
public import HodgeAtoms.Nodes.«def».iritani.descendant_loop_rational_coefficient
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.monomialExponents

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- In the base chamber of the actual curve lattice, the exponent of a mode of
nonpositive shift stays in the chamber: the chamber contains the effective curve
monoid and the `X`-side lattice direction `(0, (1, 0, -1))`, so `d + k·(0, (-1, 0, 1))`
lies in it for `k ≤ 0`. -/
@[blueprint "base_chamber_neg_shift_mem"]
theorem baseChamberNegShiftMem
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    ∀ d : Λ, d ∈ lat.2.1.1 → ∀ k : ℤ, k ≤ 0 → d + k • (0, ![-1, 0, 1]) ∈ CX := by
  intro Λ lat CX d hd k hk
  have hcones : CX = lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])} :=
    (equivariantCurveLattice_cones (K := ℂ) (R := ℂ) (X := X.over) (I := I) (r := r) (hr := hr)
      (hcodim := codimension)
      (model := ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (g := g)).1
  have hg1 : ((0, ![1, 0, -1]) : Λ) ∈ CX := by
    rw [hcones]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right
      (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton _)))
  have hks : k • ((0, ![-1, 0, 1]) : Λ) ∈ CX := by
    have hk' : 0 ≤ -k := by omega
    have heq : k • ((0, ![-1, 0, 1]) : Λ) =
        ((-k).toNat) • ((0, ![1, 0, -1]) : Λ) := by
      refine Prod.ext ?_ ?_
      · exact zsmul_zero k
      · funext i
        fin_cases i <;>
          simp [Int.toNat_of_nonneg hk']
    rw [heq]
    exact CX.nsmul_mem hg1 _
  exact CX.add_mem (AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hd)) hks

end HodgeAtoms
