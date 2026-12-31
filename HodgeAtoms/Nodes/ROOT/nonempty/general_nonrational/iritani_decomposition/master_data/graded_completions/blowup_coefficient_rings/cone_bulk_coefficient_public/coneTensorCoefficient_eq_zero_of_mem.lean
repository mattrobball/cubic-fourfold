module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms


end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])


/-- The coefficient map at `(c, mb)` vanishes on the ideal `J_N` of the cone-bulk filtration at
the level `N = coneBulkCoefficientLevel wt c mb`. -/
theorem coneTensorCoefficient_eq_zero_of_mem
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M) (mb : BulkIndex[d])
    (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)))
    (hx : x ∈ data.J (coneBulkCoefficientLevel wt c mb)) :
    coneTensorCoefficient (R := R) (S := S) (M := M) d c mb x = 0 := by
  classical
  set N := coneBulkCoefficientLevel wt c mb with hNdef
  have hx' : x ∈ (data.J N).restrictScalars R := hx
  rw [data.J_eq N] at hx'
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun r _ _ h => by rw [map_smul, h, smul_zero]) hx'
  rintro _ ⟨s, m, b, rfl, hm | hb⟩
  · have hmq : m.coeff c = 0 := by
      by_contra hne
      have hge : ((N + 1 : ℕ) : ℝ) ≤ wt c :=
        AddMonoidAlgebra.mem_supported.mp hm
          (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
      have hlt : wt c < ((Nat.floor (max 0 (wt c)) + 1 : ℕ) : ℝ) := by
        calc wt c ≤ max 0 (wt c) := le_max_right _ _
          _ < (Nat.floor (max 0 (wt c)) : ℝ) + 1 := Nat.lt_floor_add_one _
          _ = ((Nat.floor (max 0 (wt c)) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hle : ((Nat.floor (max 0 (wt c)) + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
      linarith
    change (TensorProduct.rid R S) ((TensorProduct.rid R (S ⊗[R] R))
      ((s ⊗ₜ[R] m.coeff c) ⊗ₜ[R] _)) = 0
    rw [hmq, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
  · have hJB_iff := (superPolyBulkFiltration R d).2.2.2.2.2.2.2.2
    have hsurv :
        (∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N) := by
      constructor
      · intro a
        constructor
        · intro _
          by_cases h0 : mb.1 a = 0
          · omega
          · have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
            have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
              Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
            have hleN : mb.1 a ≤ N := le_trans (le_trans (le_max_right _ _) hle)
              (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
            omega
        · intro hgt
          by_contra h0
          have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
          have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
            Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
          have hleN : a.1.1 ≤ N := le_trans (le_trans (le_max_left _ _) hle)
            (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
          omega
      · intro a ha
        have hle : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
        have hleN : a.1.1 ≤ N := le_trans hle
          (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right _ _))
        have hpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
        exact ⟨by omega, hpos⟩
    have hb0 := (hJB_iff N b).mp hb mb hsurv
    let B := (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) :
        Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
    change (TensorProduct.rid R S) ((TensorProduct.rid R (S ⊗[R] R))
      ((s ⊗ₜ[R] _) ⊗ₜ[R] (B.repr b mb))) = 0
    rw [hb0, TensorProduct.tmul_zero, map_zero, map_zero]


end HodgeAtoms.BlowupCoefficientRings
