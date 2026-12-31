module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.Algebra.DirectSum.Module

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "AH" X:max => (equivariantChowTotalModule X : Type _)

/-- Cap with a homogeneous operational class of degree `p` sends the degree-`i` piece of the
total equivariant Chow module into the degree-`(i - p)` piece. The statement is the
mapping property of `EquivariantOperationalChowClass` at the identity test, read through
`equivariantOpCap_apply_operatorAt`. -/
theorem equivariantOpCap_of_mem_class_maps_piece (X : AffineEquivariantDMStack k r)
    {p : ℤ} (d : equivariantOperationalChowRing X)
    (hd : d.val ∈ EquivariantOperationalChowClass X p) {i : ℤ}
    (x : ↥(LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i))) :
    equivariantOpCap X d (x.1 : AH X) ∈
      LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (i - p)) := by
  obtain ⟨val, hval⟩ := x
  obtain ⟨y, rfl⟩ := hval
  show equivariantOpCap X d (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y) ∈ _
  have hnat : d.val ∈ Submodule.pi Set.univ (fun a : EquivariantChowTest X =>
      LinearMap.homogeneousSubmodule (S := ℚ) (R := ℚ)
        (fun j => LinearMap.range (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) j))
        (fun j => LinearMap.range (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) j))
        (-p)) :=
    (Submodule.mem_inf.mp hd).2
  have htest : LinearMap.IsHomogeneous (d.val (EquivariantChowTest.mk X (𝟙 X.action.action)))
      (fun j => LinearMap.range (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source v) j))
      (fun j => LinearMap.range (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source v) j))
      (-p) := by
    have h3 : SMulCommClass ℚ ℚ (DirectSum ℤ fun i => ↥(EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source i)) :=
      ⟨fun r s x => smul_comm r s x⟩
    have h2 : SMulMemClass (Submodule ℚ (DirectSum ℤ fun i => ↥(EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source i))) ℚ
        (DirectSum ℤ fun i => ↥(EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source i)) :=
      ⟨fun {s} r {m} hx => Submodule.smul_mem s r hx⟩
    haveI : SMulCommClass ℚ ℚ (AH (EquivariantChowTest.mk X (𝟙 X.action.action)).source) := h3
    haveI : SMulMemClass (Submodule ℚ (DirectSum ℤ fun i => ↥(EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source i))) ℚ
        (AH (EquivariantChowTest.mk X (𝟙 X.action.action)).source) := h2
    have h0 := Submodule.mem_pi.mp hnat (EquivariantChowTest.mk X (𝟙 X.action.action))
      (Set.mem_univ _)
    exact (LinearMap.mem_homogeneousSubmodule (S := ℚ) (R := ℚ)
      (σN := Submodule ℚ (DirectSum ℤ fun i => ↥(EquivariantChowGroup
        (EquivariantChowTest.mk X (𝟙 X.action.action)).source i)))).mp h0
  show equivariantChowOperatorAt d.val X (𝟙 X.action.action)
    (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y) ∈
      LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (i - p))
  exact htest.map_mem ⟨y, rfl⟩

/-- Cap by a homogeneous class of degree `p`, applied `n` times, sends the degree-`i` piece
of the total equivariant Chow module into the degree-`(i - n * p)` piece. -/
theorem equivariantOpCap_of_mem_class_maps_piece_pow (X : AffineEquivariantDMStack k r)
    {p : ℤ} (d : equivariantOperationalChowRing X)
    (hd : d.val ∈ EquivariantOperationalChowClass X p) {i : ℤ}
    (y : EquivariantChowGroup X i) (n : ℕ) :
    ((equivariantOpCap X d) ^ n) (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y) ∈
      LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j)
        (i - (n : ℤ) * p)) := by
  induction n generalizing i y with
  | zero =>
      have h0 : i - ((0 : ℕ) : ℤ) * p = i := by push_cast; ring
      rw [pow_zero, h0]
      exact ⟨y, rfl⟩
  | succ n ih =>
      have hx : ((equivariantOpCap X d) ^ n)
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y) ∈
          LinearMap.range (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j)
            (i - (n : ℤ) * p)) :=
        ih (i := i) (y := y)
      obtain ⟨z, hz⟩ := hx
      have h := equivariantOpCap_of_mem_class_maps_piece X d hd
        (i := i - (n : ℤ) * p) ⟨DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) _ z, z, rfl⟩
      have hdeg : i - (n : ℤ) * p - p = i - ((n + 1 : ℕ) : ℤ) * p := by
        push_cast
        ring
      have hmul : ((equivariantOpCap X d) ^ (n + 1))
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y) =
          equivariantOpCap X d (((equivariantOpCap X d) ^ n)
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i y)) := by
        rw [pow_succ']
        rfl
      rw [hmul, ← hz, ← hdeg]
      exact h

end HodgeAtoms.Stack
