module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_ring
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Interval

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- Signed convolution after taking a Novikov coefficient at the compatible weight. -/
theorem zBulkSeriesCoefficient_novikov_mul
    {M : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M] {energy : M →+ ℝ}
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (val : R →ₐ[ℂ] TauCeti.NovikovSeries ℂ M energy)
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    (g : M →+ ℤ)
    (hg : ∀ v (r : R), r ∈ pieces v → ∀ u, (val r).coeff u ≠ 0 → g u = v)
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (x y : (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.1)
    (u : M) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    let δ : WithBot J → ℤ := fun i => Option.elim i 2 d
    let p : WithBot J → ZMod 2 := fun i => Option.elim i 0 ε
    let wt (a : M) (K : WithBot J →₀ ℕ) := g a + Finsupp.weight δ K
    let C := zBulkSeriesCoefficient (R := R) pieces d ε hEven hParity
    (val (C (wt u I) I hI (x * y))).coeff u =
      ∑ K ∈ (Finset.Iic I).attach, ∑ t ∈ Finset.antidiagonal u,
        (-1 : ℂ) ^ (∑ i : WithBot J, ∑ j : WithBot J,
          if j < i then (p i).val * (p j).val * K.1 i * (I - K.1) j else 0) *
        (val (C (wt t.1 K.1) K.1 (fun j hj => (Finset.mem_Iic.mp K.2 j).trans (hI j hj)) x)).coeff t.1 *
        (val (C (wt t.2 (I - K.1)) (I - K.1) (fun j hj => by
          rw [Finsupp.tsub_apply]
          exact (Nat.sub_le _ _).trans (hI j hj)) y)).coeff t.2 := by
  intro δ p wt C
  let S := zBulkSeriesRing (R := R) pieces d ε hEven hParity
  let Index := {K : WithBot J →₀ ℕ // ∀ j, p j = 1 → K j ≤ 1}
  let fam : ℤ → Type _ := fun w => ∀ K : Index, pieces (w - Finsupp.weight δ K.1)
  have off (w : ℤ) (K : WithBot J →₀ ℕ) (hK : ∀ j, p j = 1 → K j ≤ 1)
      (z : S.1.1) (a : M) (hne : w ≠ wt a K) : (val (C w K hK z)).coeff a = 0 := by
    by_contra hn
    have hm : C w K hK z ∈ pieces (w - Finsupp.weight δ K) :=
      ((show DirectSum ℤ fam from z) w ⟨K, hK⟩).2
    have := hg _ _ hm a hn
    unfold wt at hne
    omega
  have vanish (w : ℤ) (z : S.1.1) (hz : z ∈ S.1.2.2 w)
      (K : WithBot J →₀ ℕ) (hK : ∀ j, p j = 1 → K j ≤ 1)
      (a : M) (hne : w ≠ wt a K) : (val (C (wt a K) K hK z)).coeff a = 0 := by
    rw [show C (wt a K) K hK z = 0 from
      zBulkSeriesCoefficient_eq_zero_of_mem (R := R) pieces d ε hEven hParity hne K hK (x := z) hz]
    rw [map_zero, TauCeti.NovikovSeries.coeff_zero]
  have readAt (w : ℤ) (z : S.1.1) (hz : z ∈ S.1.2.2 w)
      (K : WithBot J →₀ ℕ) (hK : ∀ j, p j = 1 → K j ≤ 1) (a : M) :
      (val (C w K hK z)).coeff a = (val (C (wt a K) K hK z)).coeff a := by
    by_cases he : w = wt a K
    · rw [he]
    · rw [off w K hK z a he, vanish w z hz K hK a he]
  have prod (r s : R) (c : ℂ) :
      (val (c • (r * s))).coeff u =
        ∑ t ∈ Finset.antidiagonal u, c * (val r).coeff t.1 * (val s).coeff t.2 := by
    rw [map_smul, map_mul]
    rw [TauCeti.NovikovSeries.coeff_smul, TauCeti.NovikovSeries.coeff_mul_eq_sum
      (s := Finset.antidiagonal u) (fun _ h => Finset.HasAntidiagonal.mem_antidiagonal.mp h)
      (fun _ _ h _ _ => Finset.HasAntidiagonal.mem_antidiagonal.mpr h),
      smul_eq_mul, Finset.mul_sum]
    simp only [mul_assoc]
  have hadd (w : ℤ) (K : WithBot J →₀ ℕ) (hK : ∀ j, p j = 1 → K j ≤ 1)
      (a b : S.1.1) (r : M) :
      (val (C w K hK (a + b))).coeff r = (val (C w K hK a)).coeff r + (val (C w K hK b)).coeff r :=
    by rw [show C w K hK (a + b) = C w K hK a + C w K hK b from rfl, map_add, TauCeti.NovikovSeries.coeff_add]
  have ind (P : S.1.1 → Prop)
      (hom : ∀ w (z : S.1.1), z ∈ S.1.2.2 w → P z)
      (add : ∀ a b, P a → P b → P (a + b)) (z : S.1.1) : P z := by
    change DirectSum ℤ fam at z
    induction z using DirectSum.induction_on with
    | zero => exact hom 0 0 (S.1.2.2 0).zero_mem
    | of w a => exact hom w _ ⟨a, rfl⟩
    | add a b ha hb => exact add _ _ ha hb
  induction x using ind with
  | add a b ha hb => simp only [add_mul, hadd, mul_add, Finset.sum_add_distrib, ha, hb]
  | hom v x hx =>
    induction y using ind with
    | add a b ha hb => simp only [mul_add, hadd, Finset.sum_add_distrib, ha, hb]
    | hom w y hy =>
      unfold C at readAt vanish ⊢
      rw [zBulkSeriesCoefficient_mul_mem_homogeneous (R := R) pieces d ε hEven hParity
        v w (wt u I) x y hx hy I hI]
      by_cases he : wt u I = v + w
      · rw [ite_eq_left he]
        let ev : R →+ ℂ :=
          { toFun := fun z => (val z).coeff u
            map_zero' := by rw [map_zero, TauCeti.NovikovSeries.coeff_zero]
            map_add' := fun _ _ => by rw [map_add, TauCeti.NovikovSeries.coeff_add] }
        refine (map_sum ev _ _).trans ?_
        apply Finset.sum_congr rfl
        intro K _
        dsimp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [prod]
        apply Finset.sum_congr rfl
        intro t _
        rw [readAt v x hx, readAt w y hy]
      · rw [ite_eq_right he, map_zero, TauCeti.NovikovSeries.coeff_zero]
        symm
        apply Finset.sum_eq_zero
        intro K _
        apply Finset.sum_eq_zero
        intro t ht
        have hu := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
        have hi : K.1 + (I - K.1) = I := add_tsub_cancel_of_le (Finset.mem_Iic.mp K.2)
        have sum : wt t.1 K.1 + wt t.2 (I - K.1) = wt u I := by
          unfold wt
          have h1 := congrArg g hu
          have h2 := congrArg (Finsupp.weight δ) hi
          rw [map_add] at h1 h2
          omega
        by_cases hv : v = wt t.1 K.1
        · have hw : w ≠ wt t.2 (I - K.1) := by omega
          rw [vanish w y hy _ _ _ hw, mul_zero]
        · rw [vanish v x hx _ _ _ hv, mul_zero, zero_mul]

end HodgeAtoms
