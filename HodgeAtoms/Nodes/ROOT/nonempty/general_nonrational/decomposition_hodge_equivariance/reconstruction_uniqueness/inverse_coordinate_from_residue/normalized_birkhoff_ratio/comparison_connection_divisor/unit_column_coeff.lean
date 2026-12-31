module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section
open scoped Classical
namespace HodgeAtoms
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- In a reindexed basis the elementary columns are the constant unit columns. -/
@[blueprint "HodgeAtoms.unitColumn_matrix_coeff"]
theorem unitColumn_matrix_coeff
    {Λ K H : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    [Ring H] [Algebra ℂ H]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (p : K → ZMod 2) {nY : ℕ} (eK : K ≃ Fin nY)
    (bXt : Module.Basis K ℂ H) (dY : Fin nY → ℕ) :
    let RW := 𝒮(p,eW,A∞)
    let cY := bXt.reindex eK
    let unitColumn (j : K) (l : Λ × ℤ) (m : K →₀ ℕ) : Polynomial H :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let V_mat_1 : Matrix (Fin nY) K RW := fun o j => if o = eK j then 1 else 0
    ∀ (α : Fin nY) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat_1 α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * dY α)) *
            cY.repr ((unitColumn j (d.val, k) ν).coeff z.toNat) α
        else 0 := by
  intro RW cY unitColumn V_mat_1
  let L := Λ × ℤ
  intro α j d ν k z
  dsimp only [V_mat_1, unitColumn]
  by_cases hαj : α = eK j
  · subst hαj
    rw [ite_eq_left rfl, TauCeti.NovikovSeries.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl, TauCeti.SuperMvPowerSeries.coeff_one]
      by_cases hν0 : ν = 0
      · subst hν0; rw [ite_eq_left rfl, HahnSeries.coeff_one]
        by_cases hk0 : k = 0
        · subst hk0; rw [ite_eq_left rfl]
          have hsq0 : TauCeti.OddSquarefree p (0 : K →₀ ℕ) := by rw [TauCeti.oddSquarefree_iff]; intro _ _; simp
          have h00 : (((0 : Wdeg).val, (0 : ℤ)) : L) = 0 ∧ (0 : K →₀ ℕ) = 0 := ⟨rfl, rfl⟩
          change (1 : LaurentPolynomial ℂ).coeff z = _
          rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ), LaurentPolynomial.C_apply]
          by_cases hz0 : z = 0
          · subst hz0
            rw [ite_eq_left rfl, ite_eq_left ⟨le_rfl, hsq0⟩, ite_eq_left h00,
              Int.toNat_zero, Polynomial.coeff_C_zero,
              show TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 from map_zero _, zero_mul, pow_zero, one_mul]
            change (1 : ℂ) = (bXt.reindex eK).repr (bXt j) (eK j); simp
          · rw [ite_eq_right hz0]
            by_cases hz : 0 ≤ z
            · rw [ite_eq_left ⟨hz, hsq0⟩, ite_eq_left h00,
                Polynomial.coeff_C, ite_eq_right (by omega : z.toNat ≠ 0)]
              simp
            · rw [ite_eq_right fun h => hz h.1]
        · rw [ite_eq_right hk0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          symm; split_ifs with h1 h2
          · exact absurd (congrArg Prod.snd h2.1) hk0
          · simp
          · rfl
      · rw [ite_eq_right hν0, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        symm; split_ifs with h1 h2
        · exact absurd h2.2 hν0
        · simp
        · rfl
    · rw [ite_eq_right hd0, TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      symm; split_ifs with h1 h2
      · exact absurd (Subtype.ext (congrArg Prod.fst h2.1)) hd0
      · simp
      · rfl
  · rw [ite_eq_right hαj, TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    symm; split_ifs with h1 h2
    · rw [Polynomial.coeff_C]
      split_ifs
      · have h0 : cY.repr (bXt j) α = 0 := by
          change (bXt.reindex eK).repr (bXt j) α = 0
          rw [← show cY (eK j) = bXt j from (Module.Basis.reindex_apply bXt eK _).trans (congrArg bXt (eK.symm_apply_apply j)), Module.Basis.repr_self, Finsupp.single_eq_of_ne hαj]
        rw [h0, mul_zero]
      · simp
    · simp
    · rfl

end HodgeAtoms
