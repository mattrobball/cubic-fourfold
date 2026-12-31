module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_e0
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Chamber weights on the equivariant curve lattice: homomorphisms to the reals strictly
positive on nonzero elements of the two chamber cones, with finite sublevel sets in each
cone. They are the integer energy of `coneE0_exists` corrected by a multiple of the third
coordinate chosen per chamber. -/
@[blueprint "master_fourier_homogeneous_input_values_phi"]
theorem coneWeights_exists (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ (φX φXt : Λ →+ ℝ),
      (∀ l : Λ, l ∈ lat.2.1.2.1 → l ≠ 0 → 0 < φX l) ∧
      (∀ B : ℝ, {l : Λ | l ∈ lat.2.1.2.1 ∧ φX l ≤ B}.Finite) ∧
      (∀ l : Λ, l ∈ lat.2.1.2.2 → l ≠ 0 → 0 < φXt l) ∧
      (∀ B : ℝ, {l : Λ | l ∈ lat.2.1.2.2 ∧ φXt l ≤ B}.Finite) := by
  classical
  intro Λ lat
  obtain ⟨H, aH, bH, e₀, _, hQW2, he₀nn, he₀pos, hfinQW,
    hray1, hray2, hray3, hray4, ha_pos, hp_pos⟩ :=
    coneE0_exists X I r hr codimension g
  let QW := lat.2.1.1
  let CX := lat.2.1.2.1
  let Ct := lat.2.1.2.2
  let φX : Λ →+ ℝ :=
    { toFun := fun x => (e₀ x : ℝ) + ((aH - bH : ℤ) : ℝ) / 2 * (x.2 2 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : (x + y).2 2 = x.2 2 + y.2 2 := rfl
        simp only [map_add]
        rw [h2]
        push_cast
        ring }
  let φXt : Λ →+ ℝ :=
    { toFun := fun x => (e₀ x : ℝ) + ((-bH : ℤ) : ℝ) / 2 * (x.2 2 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : (x + y).2 2 = x.2 2 + y.2 2 := rfl
        simp only [map_add]
        rw [h2]
        push_cast
        ring }
  have hφX_apply : ∀ x : Λ,
      φX x = (e₀ x : ℝ) + ((aH - bH : ℤ) : ℝ) / 2 * (x.2 2 : ℝ) := fun x => rfl
  have hφXt_apply : ∀ x : Λ,
      φXt x = (e₀ x : ℝ) + ((-bH : ℤ) : ℝ) / 2 * (x.2 2 : ℝ) := fun x => rfl
  have hφQWX : ∀ q : Λ, q ∈ QW → φX q = (e₀ q : ℝ) := by
    intro q hq
    rw [hφX_apply, hQW2 q hq]
    simp
  have hφQWXt : ∀ q : Λ, q ∈ QW → φXt q = (e₀ q : ℝ) := by
    intro q hq
    rw [hφXt_apply, hQW2 q hq]
    simp
  have hgxX : (0 : ℝ) < φX (0, ![1, 0, -1]) := by
    have e1 : φX (0, ![1, 0, -1]) = ((aH : ℤ) : ℝ) - ((aH - bH : ℤ) : ℝ) / 2 := by
      rw [hφX_apply, hray1]
      simp
      ring
    rw [e1]
    have h1 : (0 : ℝ) < ((aH + bH : ℤ) : ℝ) := by exact_mod_cast ha_pos
    push_cast at h1 ⊢
    linarith
  have hgsX : (0 : ℝ) < φX (0, ![0, -1, 1]) := by
    have e1 : φX (0, ![0, -1, 1]) = ((bH : ℤ) : ℝ) + ((aH - bH : ℤ) : ℝ) / 2 := by
      rw [hφX_apply, hray2]
      simp
    rw [e1]
    have h1 : (0 : ℝ) < ((aH + bH : ℤ) : ℝ) := by exact_mod_cast ha_pos
    push_cast at h1 ⊢
    linarith
  have hgt1Xt : (0 : ℝ) < φXt (0, ![0, 1, -1]) := by
    have e1 : φXt (0, ![0, 1, -1]) = ((-bH : ℤ) : ℝ) - ((-bH : ℤ) : ℝ) / 2 := by
      rw [hφXt_apply, hray3]
      simp
      ring
    rw [e1]
    have h1 : (0 : ℝ) < ((-bH : ℤ) : ℝ) := by exact_mod_cast hp_pos
    linarith
  have hgt2Xt : (0 : ℝ) < φXt (0, ![0, 0, 1]) := by
    have e1 : φXt (0, ![0, 0, 1]) = ((-bH : ℤ) : ℝ) / 2 := by
      rw [hφXt_apply, hray4]
      simp
    rw [e1]
    have h1 : (0 : ℝ) < ((-bH : ℤ) : ℝ) := by exact_mod_cast hp_pos
    linarith
  have hCX : CX = QW ⊔ AddSubmonoid.closure {((0, ![1, 0, -1]) : Λ)} ⊔
      AddSubmonoid.closure {((0, ![0, -1, 1]) : Λ)} := rfl
  have hCt : Ct = QW ⊔ AddSubmonoid.closure {((0, ![0, 1, -1]) : Λ)} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : Λ)} := rfl
  have hnnQW : ∀ q : Λ, q ∈ QW → 0 ≤ e₀ q := he₀nn
  have hfinQW' : ∀ B : ℝ, {q : Λ | q ∈ QW ∧ (e₀ q : ℝ) ≤ B}.Finite := hfinQW
  refine ⟨φX, φXt, ?_, ?_, ?_, ?_⟩
  · intro l hl hl0
    exact cone_pos QW e₀ φX _ _ hφQWX he₀pos hgxX hgsX (hCX ▸ hl) hl0
  · intro B
    have h := cone_finite QW e₀ φX _ _ hφQWX hnnQW hfinQW' hgxX hgsX B
    rwa [← hCX] at h
  · intro l hl hl0
    exact cone_pos QW e₀ φXt _ _ hφQWXt he₀pos hgt1Xt hgt2Xt (hCt ▸ hl) hl0
  · intro B
    have h := cone_finite QW e₀ φXt _ _ hφQWXt hnnQW hfinQW' hgt1Xt hgt2Xt B
    rwa [← hCt] at h

end HodgeAtoms
