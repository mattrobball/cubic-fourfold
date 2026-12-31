module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

local notation "S[ℂ]" => Spec (CommRingCat.of ℂ)
local notation "Pline[ℂ]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S[ℂ])

/-- Abstract decomposition: in `Q ⊔ closure {q} ⊔ closure {s}`, every element is
a `Q` element plus natural multiples of `s` and `q`. -/
theorem fourierChamberLatticeFacts_decomp_of_eq {A : Type} [AddCommGroup A]
    {QW Ct : AddSubmonoid (A × (Fin 3 → ℤ))} {Sgen qgen : A × (Fin 3 → ℤ)}
    (hCt : Ct = QW ⊔ AddSubmonoid.closure {qgen} ⊔ AddSubmonoid.closure {Sgen}) :
    ∀ l ∈ Ct, ∃ d ∈ QW, ∃ i j : ℕ, l = d + (i • Sgen + j • qgen) := by
  intro l hl
  rw [hCt] at hl
  rcases AddSubmonoid.mem_sup.mp hl with ⟨y, hy, z, hz, hyz⟩
  rcases AddSubmonoid.mem_sup.mp hy with ⟨d, hd, x, hx, hdx⟩
  obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hx
  obtain ⟨b, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hz
  refine ⟨d, hd, b, a, ?_⟩
  rw [← hyz, ← hdx]
  abel

/-- Abstract levels bound from an energy: if `e` is positive on nonzero chamber
elements, then subtracting `i • s + j • q` leaves the chamber once `i + j` is large. -/
theorem fourierChamberLatticeFacts_levels_of_energy {A : Type} [AddCommGroup A]
    {Ct : AddSubmonoid (A × (Fin 3 → ℤ))} {Sgen qgen : A × (Fin 3 → ℤ)}
    (hs : Sgen ∈ Ct) (hq : qgen ∈ Ct) (hs0 : Sgen ≠ 0) (hq0 : qgen ≠ 0)
    (e : (A × (Fin 3 → ℤ)) →+ ℝ) (he : ∀ l ∈ Ct, l ≠ 0 → 0 < e l) :
    ∀ l ∈ Ct, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct := by
  intro l hl
  have heS : 0 < e Sgen := he Sgen hs hs0
  have heq : 0 < e qgen := he qgen hq hq0
  have hmin : 0 < min (e Sgen) (e qgen) := lt_min heS heq
  obtain ⟨k, hk⟩ := exists_nat_gt (e l / min (e Sgen) (e qgen))
  have hk' : e l < (k : ℝ) * min (e Sgen) (e qgen) := (div_lt_iff₀ hmin).mp hk
  refine ⟨k + 1, fun i j hij hmem => ?_⟩
  have he1 : e (l - (i • Sgen + j • qgen)) =
      e l - (i : ℝ) * (e Sgen) - (j : ℝ) * (e qgen) := by
    simp only [map_sub, map_add, map_nsmul, nsmul_eq_mul]
    ring
  have he2 : 0 ≤ e (l - (i • Sgen + j • qgen)) := by
    by_cases h0 : l - (i • Sgen + j • qgen) = 0
    · simp [h0]
    · exact (he _ hmem h0).le
  have hge : (k : ℝ) * min (e Sgen) (e qgen) ≤
      (i : ℝ) * (e Sgen) + (j : ℝ) * (e qgen) := by
    have hi : (i : ℝ) * min (e Sgen) (e qgen) ≤ (i : ℝ) * (e Sgen) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg i)
    have hj : (j : ℝ) * min (e Sgen) (e qgen) ≤ (j : ℝ) * (e qgen) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg j)
    have hkj : (k : ℝ) ≤ (i : ℝ) + (j : ℝ) := by
      exact_mod_cast Nat.le_trans (Nat.le_succ k) hij
    have hmul : (k : ℝ) * min (e Sgen) (e qgen) ≤
        ((i : ℝ) + (j : ℝ)) * min (e Sgen) (e qgen) :=
      mul_le_mul_of_nonneg_right hkj hmin.le
    linarith
  linarith

variable {X : Over S[ℂ]} [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom] (I : X.left.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[ℂ])
  (g : degenerationGeometry X I model)

/-- In the equivariant curve lattice, the blowup chamber `Ct` is `QW` joined with
the closures of the `S` and `𝔮` exponents. -/
theorem fourierChamberLatticeFacts_Ct_eq :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    lat.2.1.2.2 = lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])} := by
  intro lat
  rfl

/-- `QW` is contained in the blowup chamber. -/
theorem fourierChamberLatticeFacts_QW_le_Ct :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    lat.2.1.1 ≤ lat.2.1.2.2 := by
  intro lat
  exact le_sup_left.trans le_sup_left

/-- The `S` exponent lies in the blowup chamber. -/
theorem fourierChamberLatticeFacts_Sgen_mem :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    (0, ![0, 0, 1]) ∈ lat.2.1.2.2 := by
  intro lat
  exact (equivariantCurveLattice_chamber_generators ℂ X I r hr hcodim model g).2.2.1

/-- The `𝔮` exponent lies in the blowup chamber. -/
theorem fourierChamberLatticeFacts_qgen_mem :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    (0, ![0, 1, -1]) ∈ lat.2.1.2.2 := by
  intro lat
  exact (equivariantCurveLattice_chamber_generators ℂ X I r hr hcodim model g).2.2.2

/-- The sum of the `S` and `𝔮` exponents, the `y` exponent, lies in `QW`. -/
theorem fourierChamberLatticeFacts_hy_mem :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    ((0, ![0, 0, 1]) + (0, ![0, 1, -1])) ∈ lat.2.1.1 := by
  intro lat
  convert HodgeAtoms.BlowupCoefficientRings.blowupExceptionalFiberLine_mem_qW
    ℂ X I r hr hcodim model g using 1
  apply Prod.ext
  · simp
  · funext i
    fin_cases i <;> simp

/-- Every element of `QW` has third coordinate zero. -/
theorem fourierChamberLatticeFacts_hgQ_zero :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    ∀ d ∈ lat.2.1.1, d.2 2 = 0 := by
  intro lat d hd
  obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hd
  rw [← hδeq]
  show ((coordinatesAndCurveMonomials ℂ X I r hr hcodim model g).2.1 δ).2 2 = 0
  rw [coordinatesAndCurveMonomials_apply ℂ X I r hr hcodim model g δ]
  simp

omit [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] in
/-- The third coordinate of the `S` exponent is `1`. -/
theorem fourierChamberLatticeFacts_hgS :
    ((0, ![0, 0, 1]) : (oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) ×
        (Fin 3 → ℤ)).2 2 = 1 := by
  simp

omit [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] in
/-- The third coordinate of the `𝔮` exponent is `-1`. -/
theorem fourierChamberLatticeFacts_hgq :
    ((0, ![0, 1, -1]) : (oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) ×
        (Fin 3 → ℤ)).2 2 = -1 := by
  simp

/-- Every element of the blowup chamber is an element of `QW` plus natural
multiples of the `S` and `𝔮` exponents. -/
@[blueprint "master_fourier_chamber_lattice_facts"]
theorem fourierChamberLatticeFacts_Ct_decomp :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    ∀ l ∈ lat.2.1.2.2, ∃ d ∈ lat.2.1.1, ∃ i j : ℕ,
      l = d + (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) := by
  intro lat
  exact fourierChamberLatticeFacts_decomp_of_eq
    (fourierChamberLatticeFacts_Ct_eq I r hr hcodim model g)

end HodgeAtoms
