module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_cone
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
namespace HodgeAtoms

/-- On a split two-ray cone, adjust twice the base rank so each of the two
new generators has rank equal to the old rank of their sum. -/
theorem exists_splitConeRank {L : Type*} [AddCommGroup L] (Q : AddSubmonoid L)
    (r t : L →+ ℤ) (hr : ∀ l ∈ Q, l ≠ 0 → 0 < r l) (ht : ∀ l ∈ Q, t l = 0)
    (u v : L) (hu : t u = -1) (hv : t v = 1) (hm : u + v ∈ Q) (hne : u + v ≠ 0) :
    ∃ w : L →+ ℤ, ∀ l ∈ Q ⊔ AddSubmonoid.closure {u} ⊔ AddSubmonoid.closure {v},
      l ≠ 0 → 0 < w l := by
  let w := (r + r) + (r u - r v) • t
  have hw (x) : w x = r x + r x + (r u - r v) * t x := by
    simp [w, zsmul_eq_mul]
  have hp := hr _ hm hne
  rw [map_add] at hp
  have hwu : 0 < w u := by rw [hw,hu,mul_neg_one]; omega
  have hwv : 0 < w v := by rw [hw,hv,mul_one]; omega
  have hwQ : ∀ q ∈ Q, q ≠ 0 → 0 < w q := by
    intro q hq hn
    rw [hw,ht q hq,mul_zero,add_zero]
    exact add_pos (hr q hq hn) (hr q hq hn)
  refine ⟨w, fun l hl hn => ?_⟩
  have h := cone_pos Q w ((Int.castAddHom ℝ).comp w) u v (fun _ _ => rfl) hwQ
    (show (0 : ℝ) < (w u : ℝ) from Int.cast_pos.mpr hwu)
    (show (0 : ℝ) < (w v : ℝ) from Int.cast_pos.mpr hwv) hl hn
  exact Int.cast_pos.mp (show (0 : ℝ) < (w l : ℝ) from h)

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Positive integral ranks on both divisor chambers of the master lattice. -/
theorem exists_divisorChamberRanks
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    (∃ w : _ →+ ℤ, ∀ l ∈ lat.2.1.2.1, l ≠ 0 → 0 < w l) ∧
    (∃ w : _ →+ ℤ, ∀ l ∈ lat.2.1.2.2, l ≠ 0 → 0 < w l) := by
  intro lat
  obtain ⟨rk,_,hp,_⟩ := exists_center_integral_rank X I r hr codimension g
  obtain ⟨h₁,h₂⟩ := BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hflat : ∀ l ∈ lat.2.1.1, l.2 2 = 0 := fun _ h =>
    equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g h
  obtain ⟨cx,ct⟩ := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  rw [show lat.2.1.2.1 = _ from cx, show lat.2.1.2.2 = _ from ct]
  have hvec : (![1,0,-1] : Fin 3 → ℤ) + ![0,-1,1] = ![1,-1,0] := by
    funext i; fin_cases i <;> norm_num [Pi.add_apply]
  have hvec' : (![0,1,-1] : Fin 3 → ℤ) + ![0,0,1] = ![0,1,0] := by
    funext i; fin_cases i <;> norm_num [Pi.add_apply]
  constructor
  · refine exists_splitConeRank _ rk { toFun := fun l => l.2 2, map_zero' := rfl, map_add' := fun _ _ => rfl } hp hflat _ _ rfl rfl ?_ ?_
    · rw [Prod.mk_add_mk, zero_add, hvec]
      exact h₁
    · intro h
      rw [Prod.mk_add_mk, hvec] at h
      exact one_ne_zero (α := ℤ) (congrArg (fun l => l.2 0) h)
  · refine exists_splitConeRank _ rk { toFun := fun l => l.2 2, map_zero' := rfl, map_add' := fun _ _ => rfl } hp hflat _ _ rfl rfl ?_ ?_
    · rw [Prod.mk_add_mk, zero_add, hvec']
      exact h₂
    · intro h
      rw [Prod.mk_add_mk, hvec'] at h
      exact one_ne_zero (α := ℤ) (congrArg (fun l => l.2 1) h)

end HodgeAtoms
