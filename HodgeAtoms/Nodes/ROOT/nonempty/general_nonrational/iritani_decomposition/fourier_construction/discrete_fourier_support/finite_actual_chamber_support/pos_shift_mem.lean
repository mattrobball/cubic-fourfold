module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_chamber_finiteness

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- In the base chamber of the actual curve lattice, the exponent of a mode of positive
shift stays in the chamber once the pole-support decomposition is known: if the coordinate
of an effective master curve class splits as `coord d = (0, (k, -k, 0)) + e` with `e` in the
effective master curve monoid and `k > 0`, then `coord d + k·(0, (-1, 0, 1))` lies in the
base chamber monoid, because it equals `e + k·(0, (0, -1, 1))` and both summands lie in the
chamber. -/
@[blueprint "base_chamber_pos_shift_mem"]
theorem baseChamberPosShiftMem
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let exponent (d : D) (k : ℤ) : Λ := coord d + k • (0, ![-1, 0, 1])
    ∀ (d : D) (k : ℤ), 0 < k → (∃ e ∈ lat.2.1.1, coord d = (0, ![k, -k, 0]) + e) →
      exponent d k ∈ CX := by
  dsimp only
  intro d k hk ⟨e, heQ, he⟩
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  have hcone : CX = lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])} :=
    (equivariantCurveLattice_cones (K := ℂ) (R := ℂ) (X := X.over) (I := I) (r := r)
      (hr := hr) (hcodim := codimension)
      (model := ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (g := g)).1
  have heCX : e ∈ CX := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left heQ)
  have hwCX : ((0, ![0, -1, 1]) : Λ) ∈ CX := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton _))
  have hk' : 0 ≤ k := hk.le
  have hkw : k • ((0, ![0, -1, 1]) : Λ) ∈ CX := by
    have heq : k • ((0, ![0, -1, 1]) : Λ) = ((k.toNat) : ℕ) • ((0, ![0, -1, 1]) : Λ) := by
      refine Prod.ext ?_ ?_
      · exact zsmul_zero k
      · funext i
        fin_cases i <;> simp [Int.toNat_of_nonneg hk']
    rw [heq]
    exact CX.nsmul_mem hwCX _
  rw [he, baseVectorExpansionPositive (N₁[X.over]) k e]
  exact CX.add_mem heCX hkw

end HodgeAtoms
