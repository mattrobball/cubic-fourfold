module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section
open scoped Classical BigOperators
namespace HodgeAtoms

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

variable {G K I H : Type} [AddCommGroup G]
  [Fintype I] [Semiring H] [Module ℂ H] {n : ℕ}
  (Wdeg : AddSubmonoid G) (eW : Wdeg →+ ℝ) (p : K → ZMod 2)
  (e : I ≃ Fin n) (c : Module.Basis (Fin n) ℂ H) (φ : I → H)
  (hc : ∀ i, c (e i) = φ i) (dI : I → ℕ)
  (sgn : (K →₀ ℕ) → ℕ → ℂ) (hsq : ∀ m q, sgn m q * sgn m q = 1)
  (row : I → K)

include hc hsq in
/-- Signed reading of a matrix with no negative powers gives supported columns.
Reindexing their coordinates and applying the signs again recovers the matrix. -/
@[blueprint "HodgeAtoms.comparison_signed_column"]
theorem comparison_signed_column :
    let RW := 𝒮(p,eW,A∞)
    let L := G × ℤ
    let coef (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    ∀ (U : Matrix K K RW)
      (_ : ∀ i j d m k (z : ℤ), z < 0 → coef (U i j) d m k z = 0)
      (v : K → L → (K →₀ ℕ) → Polynomial H),
      (∀ j l m n, (v j l m).coeff n = ∑ i : I,
        (if h : l.1 ∈ Wdeg then sgn m (dI i) * coef (U (row i) j) ⟨l.1,h⟩ m l.2 n else 0) • φ i) →
      (∀ j l m, l.1 ∉ Wdeg → v j l m = 0) ∧
      ∀ (α : Fin n) (j : K) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
        coef (U (row (e.symm α)) j) d m k z =
          if 0 ≤ z ∧ TauCeti.OddSquarefree p m then
            sgn m (dI (e.symm α)) * c.repr ((v j (d.val,k) m).coeff z.toNat) α else 0 := by
  intro RW L coef U hpos v hv
  constructor
  · intro j l m hl
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun n => ?_
    rw [hv, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun _ _ => by rw [dite_eq_right hl, zero_smul]
  intro α j d m k z
  by_cases hs : TauCeti.OddSquarefree p m
  · by_cases hz : 0 ≤ z
    · rw [ite_eq_left ⟨hz,hs⟩, hv, map_sum, Finsupp.finsetSum_apply,
        Finset.sum_eq_single (e.symm α)]
      · rw [map_smul, Finsupp.smul_apply, ← hc, Equiv.apply_symm_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          dite_eq_left d.property, Int.toNat_of_nonneg hz, ← mul_assoc, hsq, one_mul]
      · intro i _ hi
        rw [map_smul, Finsupp.smul_apply, ← hc, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (fun h => hi (e.injective (h.symm.trans
            (Equiv.apply_symm_apply e α).symm))), smul_zero]
      · exact fun hm => (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right (fun h => hz h.1)]
      exact hpos _ _ _ _ _ _ (lt_of_not_ge hz)
  · rw [ite_eq_right (fun h => hs h.2)]
    dsimp only [coef]
    rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hs, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

include hc hsq in
/-- On a block whose rows are the signed coordinates of a supported family,
the signed basis sum reads back each polynomial coefficient of the family. -/
@[blueprint "HodgeAtoms.comparison_signed_readback"]
theorem comparison_signed_readback :
    let RW := 𝒮(p,eW,A∞)
    let L := G × ℤ
    let coef (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    ∀ (R : Matrix K K RW) (T : Matrix (Fin n) K RW)
      (v : K → L → (K →₀ ℕ) → Polynomial H),
      (∀ j l m, l.1 ∉ Wdeg → v j l m = 0) →
      (∀ o j (d : Wdeg) m k (u : ℕ), coef (T o j) d m k (u : ℤ) =
          sgn m (dI (e.symm o)) * c.repr ((v j (d.val,k) m).coeff u) o) →
      ∀ j l m u, (∀ i, R (row i) j = T (e i) j) →
        (v j l m).coeff u = ∑ i : I,
          (if h : l.1 ∈ Wdeg then sgn m (dI i) * coef (R (row i) j) ⟨l.1,h⟩ m l.2 u else 0) • φ i := by
  intro RW L coef R T v hv hT j l m u hr
  by_cases hl : l.1 ∈ Wdeg
  · refine (c.sum_repr _).symm.trans ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left hl, hr, Equiv.apply_symm_apply, hT, ← hc, Equiv.apply_symm_apply,
      ← mul_assoc, hsq, one_mul]
  · rw [hv j l m hl, Polynomial.coeff_zero]
    exact (Finset.sum_eq_zero fun _ _ => by rw [dite_eq_right hl, zero_smul]).symm

end HodgeAtoms
