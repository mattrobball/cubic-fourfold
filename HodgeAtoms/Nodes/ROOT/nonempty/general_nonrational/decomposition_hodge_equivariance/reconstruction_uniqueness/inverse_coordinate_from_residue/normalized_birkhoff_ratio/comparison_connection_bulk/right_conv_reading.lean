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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.right_conv_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Read a comparison matrix times a constant-in-z matrix as the signed action
on polynomial columns, for any selected block of cohomology rows. -/
@[blueprint "HodgeAtoms.rightConv_reading_mul"]
theorem rightConv_reading_mul
    (Y : SmoothProjectiveComplexVariety)
    {Λ K ι : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K] [Fintype ι]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hen : (∀ d : Wdeg, d ≠ 0 → 0 < eW d) ∧ ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (deg : K → ℤ) (q : K → ℕ)
    (hp : ∀ i, Odd (deg i) ↔ p i = 1) (hq : ∀ i, (q i : ZMod 2) = p i)
    (Ψ M : Matrix K K (𝒮(p, eW, A∞)))
    (w : K → K → (Λ × ℤ) → (K →₀ ℕ) → ℂ)
    (hw : ∀ i j l u, l.1 ∉ Wdeg → w i j l u = 0) :
    let L := Λ × ℤ
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (a : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * a)
    (∀ i j d m k, coefW (M i j) d m k 0 = sgn m (q i) * w i j (d.val,k) m) →
    (∀ i j d m k z, z ≠ 0 → coefW (M i j) d m k z = 0) →
    (∀ i j d m k z, z < 0 → coefW (Ψ i j) d m k z = 0) →
    ∀ (row : ι → K) (a : ι → ℕ) (b : Module.Basis ι ℂ H) (φ : ι → H),
    (∀ i, b i = φ i) →
    (∀ i j d m, ((Ψ (row i) j).coeff d).coeff m ≠ 0 →
      (oddDegree p m : ZMod 2) = (a i : ZMod 2) + p j) →
    let read (A : Matrix K K RW) (i : ι) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if h : l.1 ∈ Wdeg then sgn m (a i) * coefW (A (row i) j) ⟨l.1,h⟩ m l.2 n else 0
    ∀ v : K → L → (K →₀ ℕ) → Polynomial H,
    (∀ j l m n, (v j l m).coeff n = ∑ i, read Ψ i j l m n • φ i) →
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    ∀ j l m n,
    (∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
      ∑ i : K, w i j s.1 s.2 • v i (l - s.1) (m - s.2)).coeff n =
      ∑ i, read (Ψ * M) i j l m n • φ i := by
  intro L H RW coefW sgn hM hMz hΨ row a b φ hb hpar read v hv sign j l m n
  let e := Fintype.equivFin ι
  let B := b.reindex e
  let V : Matrix (Fin (Fintype.card ι)) K RW := fun o i => Ψ (row (e.symm o)) i
  let s (i j : K) (l : L) (u : K →₀ ℕ) := Polynomial.C (w i j l u)
  have hB : ∀ i, B (e i) = φ i := fun i => by
    exact (Module.Basis.reindex_apply b e (e i)).trans ((congrArg b (e.symm_apply_apply i)).trans (hb i))
  have hvout : ∀ i l u, l.1 ∉ Wdeg → v i l u = 0 := fun i l u hl => by
    ext n
    simp only [hv, read, dite_eq_right hl, zero_smul, Finset.sum_const_zero, Polynomial.coeff_zero]
  have hvlow : ∀ i (d : Wdeg) u, ∃ lo : ℤ, ∀ k < lo, v i (d.val,k) u = 0 := by
    intro i d u
    choose lo hlo using fun t : ι => laurentSeries_coeff_low (((Ψ (row t) i).coeff d).coeff u)
    obtain ⟨k₀,hk₀⟩ := (Set.finite_range lo).bddBelow
    refine ⟨k₀, fun k hk => AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)⟩
    rw [hv, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    dsimp only [read, coefW]
    rw [dite_eq_left d.property, hlo t k (lt_of_lt_of_le hk (hk₀ (Set.mem_range_self t)))]
    simp
  have hwlow : ∀ i (d : Wdeg) u, ∃ lo : ℤ, ∀ k < lo, w i j (d.val,k) u = 0 := by
    intro i d u
    obtain ⟨lo,hlo⟩ := laurentSeries_coeff_low (((M i j).coeff d).coeff u)
    refine ⟨lo, fun k hk => ?_⟩
    have hz := hM i j d u k
    dsimp only [coefW] at hz
    rw [hlo k hk] at hz
    exact (mul_eq_zero.mp (show sgn u (q i) * w i j (d.val,k) u = 0 from hz.symm)).resolve_left
      (pow_ne_zero _ (by norm_num))
  have hV : ∀ o i d u k z, coefW (V o i) d u k z =
      if 0 ≤ z ∧ OddSquarefree p u then sgn u (a (e.symm o)) *
        B.repr ((v i (d.val,k) u).coeff z.toNat) o else 0 := by
    intro o i d u k z
    by_cases hsq : OddSquarefree p u
    · by_cases hz : 0 ≤ z
      · have hr : ∀ t, B.repr (φ t) o = if t = e.symm o then 1 else 0 := fun t => by
          rw [← hB, Module.Basis.repr_self]
          by_cases ht : t = e.symm o
          · rw [ht, e.apply_symm_apply, Finsupp.single_eq_same, ite_eq_left rfl]
          · rw [Finsupp.single_eq_of_ne (fun he => ht (by rw [he, e.symm_apply_apply])), ite_eq_right ht]
        rw [ite_eq_left ⟨hz,hsq⟩, hv, map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hr]
        rw [Finset.sum_eq_single (e.symm o) (fun t _ ht => by rw [ite_eq_right ht, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
        dsimp only [read, V, sgn]
        rw [dite_eq_left d.property, Int.toNat_of_nonneg hz, ← mul_assoc, ← pow_add, ← two_mul,
          pow_mul, neg_one_sq, one_pow, one_mul]
      · rw [ite_eq_right fun h => hz h.1]
        exact hΨ _ _ _ _ _ _ (lt_of_not_ge hz)
    · rw [ite_eq_right fun h => hsq h.2]
      dsimp only [coefW]
      rw [((V o i).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq]
      rfl
  have hS : ∀ i j d u k z, coefW (M i j) d u k z =
      if 0 ≤ z ∧ OddSquarefree p u then sgn u (q i) *
        (s i j (d.val,k) u).coeff z.toNat else 0 := by
    intro i j d u k z
    by_cases hsq : OddSquarefree p u
    · by_cases hz : z = 0
      · subst z
        rw [ite_eq_left ⟨le_rfl,hsq⟩, hM]
        simp [s]
      · rw [hMz i j d u k z hz]
        split
        · next h => dsimp only [s]; rw [Polynomial.coeff_C,
            ite_eq_right (show z.toNat ≠ 0 by omega), mul_zero]
        · rfl
    · rw [ite_eq_right fun h => hsq h.2]
      dsimp only [coefW]
      rw [((M i j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq]
      rfl
  have hright := (rightConv_eq_matrix_mul Y Wdeg eW hen.1 hen.2 p deg q hp hq B
    (fun o => a (e.symm o)) v hvout V hV (fun o => hpar (e.symm o)) s
    (fun i j l u hl => by simp [s, hw i j l u hl]) M hS).2
  exact rightConv_coeff_sum_eq Wdeg eW hen p deg hp (fun i => w i j)
    (fun i => hw i j) hwlow l m n e B φ hB a v hvout hvlow
    (fun i => (Ψ * M) (row i) j) (fun o d k => hright o j d m k n)

end HodgeAtoms
