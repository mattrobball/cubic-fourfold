module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_ring
public import Mathlib.Data.Finsupp.Order

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- Multiplication by the `z` coordinate shifts total degree by `2` and raises the `z` exponent
by one; at profile `I` its signed bulk coefficient is the coefficient of the original series at
degree `t - 2` and profile `I - e_z`, and zero when the `z` exponent of `I` is zero. -/
theorem zBulkSeriesCoefficient_mul_coordinate_bot
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (t : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (x : (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity t I hI
      (((zBulkSeriesOperations (R := R) pieces d ε hEven hParity).2.1
        (⊥ : WithBot J)) * x) =
      if I ⊥ = 0 then 0 else
        zBulkSeriesCoefficient pieces d ε hEven hParity (t - 2)
          (I - Finsupp.single (⊥ : WithBot J) 1)
          (fun j hj => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (hI j hj)) x := by
  classical
  let zDegree : WithBot J → ℤ := fun j => Option.elim j 2 d
  let zParity : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hZParity : ∀ j, (zDegree j : ZMod 2) = zParity j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let F := @HodgeAtoms.signedCoefficientFamily 𝕜 R inferInstance inferInstance inferInstance
    pieces inferInstance (WithBot J) inferInstance inferInstance
    zDegree zParity hEven hZParity
  letI : ∀ v : ℤ, AddCommGroup (F.2.2.2.1 v) := by
    intro v
    change AddCommGroup (∀ K : F.2.2.1,
      ↥(pieces (v - Finsupp.weight zDegree K.1)))
    exact @Pi.addCommGroup F.2.2.1
      (fun K => ↥(pieces (v - Finsupp.weight zDegree K.1)))
      (fun K => @Submodule.addCommGroup 𝕜 R inferInstance inferInstance inferInstance
        (pieces (v - Finsupp.weight zDegree K.1)))
  let zRing := zBulkSeriesRing (R := R) pieces d ε hEven hParity
  let ops := zBulkSeriesOperations (R := R) pieces d ε hEven hParity
  let z : zRing.1.1 := ops.2.1 (⊥ : WithBot J)
  have hzmem : z ∈ zRing.1.2.2 2 := by
    dsimp only [z, ops, zRing, zBulkSeriesOperations, zBulkSeriesRing,
      signedSeriesRingData]
    exact ⟨_, rfl⟩
  have hzcoeff : ∀ (K : WithBot J →₀ ℕ)
      (hK : ∀ j : WithBot J, Option.elim j 0 ε = 1 → K j ≤ 1),
      zBulkSeriesCoefficient pieces d ε hEven hParity 2 K hK z =
        if K = Finsupp.single (⊥ : WithBot J) 1 then (1 : R) else 0 := by
    intro K hK
    have h := zBulkSeriesCoefficient_coordinate (R := R) pieces d ε hEven hParity
      (⊥ : WithBot J) 2 K hK
    have h2 : Option.elim (⊥ : WithBot J) 2 d = 2 := rfl
    rw [h2, if_pos rfl] at h
    simpa [z, ops] using h
  have hsign : ∀ (K : WithBot J →₀ ℕ),
      K = Finsupp.single (⊥ : WithBot J) 1 →
      (∑ i : WithBot J, ∑ j : WithBot J,
        if j < i then (Option.elim i 0 ε).val * (Option.elim j 0 ε).val *
          K i * (I - K) j else 0) = 0 := by
    intro K hK
    subst hK
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i = ⊥
    · subst hi
      simp
    · have hne : (⊥ : WithBot J) ≠ i := fun h => hi h.symm
      simp [Finsupp.single_apply, hne]
  have hzero : ∀ (u : ℤ) (J' : WithBot J →₀ ℕ)
      (hJ' : ∀ j : WithBot J, Option.elim j 0 ε = 1 → J' j ≤ 1),
      zBulkSeriesCoefficient pieces d ε hEven hParity u J' hJ'
        (0 : DirectSum ℤ F.2.2.2.1) = 0 := by
    intro u J' hJ'
    have hmem : (0 : DirectSum ℤ F.2.2.2.1) ∈ zRing.1.2.2 (u + 1) := by
      exact ⟨0, map_zero _⟩
    exact zBulkSeriesCoefficient_eq_zero_of_mem (R := R) pieces d ε hEven hParity
      (v := u + 1) (w := u) (by omega) J' hJ'
      (x := (0 : DirectSum ℤ F.2.2.2.1)) hmem
  have hcoeff_add : ∀ (u : ℤ) (I' : WithBot J →₀ ℕ)
      (hI' : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I' j ≤ 1)
      (A B : DirectSum ℤ F.2.2.2.1),
      zBulkSeriesCoefficient pieces d ε hEven hParity u I' hI' (A + B) =
        zBulkSeriesCoefficient pieces d ε hEven hParity u I' hI' A +
        zBulkSeriesCoefficient pieces d ε hEven hParity u I' hI' B := by
    intro u I' hI' A B
    rfl
  induction x using DirectSum.induction_on with
  | zero =>
    have hzero_mem : (0 : DirectSum ℤ F.2.2.2.1) ∈ zRing.1.2.2 0 := by
      exact ⟨0, map_zero _⟩
    rw [zBulkSeriesCoefficient_mul_mem_homogeneous (R := R) pieces d ε hEven hParity
      2 0 t z (0 : DirectSum ℤ F.2.2.2.1) hzmem hzero_mem I hI]
    by_cases hbot : I ⊥ = 0
    · rw [if_pos hbot]
      by_cases ht : t = 2 + 0
      · rw [if_pos ht]
        apply Finset.sum_eq_zero
        intro K _
        have hz0 := hzero 0 (I - K.1)
          (fun j hj => by rw [Finsupp.tsub_apply]; exact (Nat.sub_le _ _).trans (hI j hj))
        simp [hz0]
      · rw [if_neg ht]
    · rw [if_neg hbot]
      by_cases ht : t = 2 + 0
      · rw [if_pos ht]
        apply Finset.sum_eq_zero
        intro K _
        have hz0 := hzero 0 (I - K.1)
          (fun j hj => by rw [Finsupp.tsub_apply]; exact (Nat.sub_le _ _).trans (hI j hj))
        simp [hz0]
      · rw [if_neg ht, hzero]
  | of v a =>
    have hxmem : DirectSum.of F.2.2.2.1 v a ∈ zRing.1.2.2 v := ⟨a, rfl⟩
    rw [zBulkSeriesCoefficient_mul_mem_homogeneous (R := R) pieces d ε hEven hParity
      2 v t z (DirectSum.of F.2.2.2.1 v a) hzmem hxmem I hI]
    by_cases hbot : I ⊥ = 0
    · rw [if_pos hbot]
      by_cases ht : t = 2 + v
      · rw [if_pos ht]
        apply Finset.sum_eq_zero
        intro K _
        have hKle : K.1 ≤ I := Finset.mem_Iic.mp K.2
        have hKbot : K.1 ⊥ = 0 := by
          have h := hKle ⊥
          change K.1 ⊥ ≤ I ⊥ at h
          omega
        have hKne : K.1 ≠ Finsupp.single (⊥ : WithBot J) 1 := by
          intro h
          have hval := congrArg (fun f : WithBot J →₀ ℕ => f ⊥) h
          rw [hKbot] at hval
          exact absurd hval.symm (by norm_num)
        have hz0 := hzcoeff K.1 (fun j hj => (hKle j).trans (hI j hj))
        rw [if_neg hKne] at hz0
        simp [hz0]
      · rw [if_neg ht]
    · rw [if_neg hbot]
      have hIpos : 1 ≤ I ⊥ := by omega
      let K0 : WithBot J →₀ ℕ := Finsupp.single (⊥ : WithBot J) 1
      have hK0le : K0 ≤ I := by
        intro j
        by_cases hj : j = ⊥
        · subst hj
          simp [K0, hIpos]
        · simp [K0, Finsupp.single_apply, hj]
      have hK0adm : ∀ j : WithBot J, Option.elim j 0 ε = 1 → K0 j ≤ 1 := by
        intro j hj
        cases j with
        | bot =>
          change (0 : ZMod 2) = 1 at hj
          exact absurd hj (by decide)
        | coe j =>
          have hne : (⊥ : WithBot J) ≠ (j : WithBot J) := WithBot.coe_ne_bot.symm
          simp [K0, hne]
      have hsub : ∀ j : WithBot J, Option.elim j 0 ε = 1 →
          ((I - Finsupp.single (⊥ : WithBot J) 1 : WithBot J →₀ ℕ)) j ≤ 1 := by
        intro j hj
        rw [Finsupp.tsub_apply]
        exact (Nat.sub_le _ _).trans (hI j hj)
      have hattach : (⟨K0, Finset.mem_Iic.mpr hK0le⟩ : ↥(Finset.Iic I)) ∈
          (Finset.Iic I).attach := Finset.mem_attach _ _
      have hsum :
          (∑ K ∈ (Finset.Iic I).attach,
            (-1 : 𝕜) ^ (∑ i : WithBot J, ∑ j : WithBot J,
              if j < i then (Option.elim i 0 ε).val * (Option.elim j 0 ε).val *
                K.1 i * (I - K.1) j else 0) •
              (zBulkSeriesCoefficient pieces d ε hEven hParity 2 K.1
                  (fun j hj => (Finset.mem_Iic.mp K.2 j).trans (hI j hj)) z *
                zBulkSeriesCoefficient pieces d ε hEven hParity v (I - K.1)
                  (fun j hj => by
                    rw [Finsupp.tsub_apply]
                    exact (Nat.sub_le _ _).trans (hI j hj))
                  (DirectSum.of F.2.2.2.1 v a))) =
          zBulkSeriesCoefficient pieces d ε hEven hParity v (I - K0) hsub
            (DirectSum.of F.2.2.2.1 v a) := by
        rw [Finset.sum_eq_single (⟨K0, Finset.mem_Iic.mpr hK0le⟩ : ↥(Finset.Iic I))]
        · dsimp only
          rw [hzcoeff K0 hK0adm, if_pos rfl, hsign K0 rfl, pow_zero, one_smul,
            one_mul]
        · intro K _ hKne
          have hKne' : K.1 ≠ K0 := fun h => hKne (Subtype.ext h)
          have hz0 : zBulkSeriesCoefficient pieces d ε hEven hParity 2 K.1
              (fun j hj => (Finset.mem_Iic.mp K.2 j).trans (hI j hj)) z = 0 := by
            rw [hzcoeff K.1 (fun j hj => (Finset.mem_Iic.mp K.2 j).trans (hI j hj))]
            exact if_neg hKne'
          simp [hz0]
        · intro hnot
          exact absurd hattach hnot
      by_cases ht : t = 2 + v
      · rw [if_pos ht, hsum]
        have ht' : t - 2 = v := by omega
        rw [ht']
      · rw [if_neg ht]
        have hne : v ≠ t - 2 := by omega
        exact (zBulkSeriesCoefficient_eq_zero_of_mem (R := R) pieces d ε hEven hParity
          hne (I - Finsupp.single (⊥ : WithBot J) 1) hsub hxmem).symm
  | add x y ihx ihy =>
    let hsub : ∀ j : WithBot J, Option.elim j 0 ε = 1 →
        ((I - Finsupp.single (⊥ : WithBot J) 1 : WithBot J →₀ ℕ)) j ≤ 1 :=
      fun j hj => by
        rw [Finsupp.tsub_apply]
        exact (Nat.sub_le _ _).trans (hI j hj)
    let xR : zRing.1.1 := x
    let yR : zRing.1.1 := y
    change zBulkSeriesCoefficient (R := R) pieces d ε hEven hParity t I hI
        (z * (xR + yR)) =
      if I ⊥ = 0 then 0 else
        zBulkSeriesCoefficient (R := R) pieces d ε hEven hParity (t - 2)
          (I - Finsupp.single (⊥ : WithBot J) 1) hsub (xR + yR)
    rw [mul_add, zBulkSeriesCoefficient_add, ihx, ihy]
    by_cases hbot : I ⊥ = 0
    · rw [if_pos hbot, if_pos hbot, if_pos hbot, add_zero]
    · rw [if_neg hbot, if_neg hbot, if_neg hbot, zBulkSeriesCoefficient_add]

end HodgeAtoms
