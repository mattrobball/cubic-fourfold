module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

/-- Let `B` be the Novikov series ring of a monoid `M` with energy positive away from zero over a
field `K`, and let `τ_1, …, τ_b ∈ B[[t̃_1, …, t̃_n]]` be such that the rows
`(q₀(∂τ_a/∂t̃_k|_{t̃=0}))_k` of their linear parts at `Q = 0` are linearly independent over `K`.
Then the family `η_a = τ_a − τ_a(0)` can be substituted, and the `B`-algebra substitution
`B[[η_1, …, η_b]] → B[[t̃_1, …, t̃_n]]` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion"]
theorem base_submersion_injective {M K : Type*} [AddCommMonoid M] [Field K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    {n b : ℕ} (τ : Fin b → MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy))
    (hrank : LinearIndependent K fun a : Fin b => fun k : Fin n =>
      (MvPowerSeries.coeff (Finsupp.single k 1) (τ a)).coeff 0) :
    let η : Fin b → MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy) :=
      fun a => τ a - MvPowerSeries.C (MvPowerSeries.constantCoeff (τ a))
    MvPowerSeries.HasSubst η ∧
      Function.Injective
        (MvPowerSeries.subst (R := TauCeti.NovikovSeries K M energy) η) := by
  intro η
  classical
  have hη0 : ∀ a, MvPowerSeries.constantCoeff (η a) = 0 := by
    intro a
    simp [η]
  have hsub : MvPowerSeries.HasSubst η := by
    refine ⟨fun a => ?_, fun d => Set.toFinite _⟩
    rw [hη0 a]
    exact IsNilpotent.zero
  refine ⟨hsub, ?_⟩
  intro F G hFG
  have hker : ∀ H : MvPowerSeries (Fin b) (TauCeti.NovikovSeries K M energy),
      MvPowerSeries.subst η H = 0 → H = 0 := by
    intro H hH
    by_contra hH0
    have hrank' : LinearIndependent K
        (Matrix.of fun (a : Fin b) (k : Fin n) =>
          (MvPowerSeries.coeff (Finsupp.single k 1) (τ a)).coeff 0).row :=
      hrank
    obtain ⟨e, he⟩ :=
      (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero).mp hrank'
    have hdet : (Matrix.of fun a j : Fin b =>
        ((Matrix.of fun a j : Fin b => MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) a j).coeff 0).det ≠ 0 :=
      he
    obtain ⟨hunit, -⟩ := minor_determinant_isUnit energy positive τ (⇑e) hdet
    haveI hInv : Invertible
        (Matrix.of fun a j : Fin b => MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) :=
      Matrix.invertibleOfIsUnitDet _ hunit
    have hLN : (Matrix.of fun a j : Fin b => MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) *
        Invertible.invOf (Matrix.of fun a j : Fin b => MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) = 1 :=
      Invertible.mul_invOf_self
    have hLlink : ∀ a j, MvPowerSeries.coeff (Finsupp.single (e j) 1) (η a) =
        MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a) := by
      intro a j
      have hne : (Finsupp.single (e j) 1 : Fin n →₀ ℕ) ≠ 0 :=
        fun h => one_ne_zero (Finsupp.single_eq_zero.mp h)
      simp [η, MvPowerSeries.coeff_C, hne]
    have hu : ∀ a : Fin b,
        (MvPolynomial.aeval (fun k : Fin n => ∑ j : Fin b,
          if (e j : Fin n) = k then
            ∑ a', MvPolynomial.C
              (Invertible.invOf (Matrix.of fun a j : Fin b =>
                MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
              MvPolynomial.X a' else 0))
          (∑ k : Fin n, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
            MvPolynomial.X k)
        = MvPolynomial.X a := by
      intro a
      rw [map_sum]
      have hexpand : ∀ k : Fin n, (MvPolynomial.aeval (fun k : Fin n => ∑ j : Fin b,
            if (e j : Fin n) = k then
              ∑ a', MvPolynomial.C
                (Invertible.invOf (Matrix.of fun a j : Fin b =>
                  MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
                MvPolynomial.X a' else 0))
          (MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
            MvPolynomial.X k) =
          ∑ j : Fin b, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
            (if (e j : Fin n) = k then
              ∑ a', MvPolynomial.C
                (Invertible.invOf (Matrix.of fun a j : Fin b =>
                  MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
                MvPolynomial.X a' else 0) := by
        intro k
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
        rw [Finset.mul_sum]
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      have hcollapse : ∀ j : Fin b, (∑ k : Fin n,
            MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
            (if (e j : Fin n) = k then
              ∑ a', MvPolynomial.C
                (Invertible.invOf (Matrix.of fun a j : Fin b =>
                  MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
                MvPolynomial.X a' else 0)) =
          MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single (e j) 1) (η a)) *
          (∑ a', MvPolynomial.C
            (Invertible.invOf (Matrix.of fun a j : Fin b =>
              MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
            MvPolynomial.X a') := by
        intro j
        rw [Finset.sum_eq_single (e j)]
        · simp
        · intro k' _ hk'
          rw [if_neg (fun h => hk' h.symm)]
          simp
        · simp
      simp_rw [hcollapse]
      simp_rw [hLlink a]
      have hstep3 : ∀ j : Fin b, MvPolynomial.C
            (MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) *
          (∑ a', MvPolynomial.C
            (Invertible.invOf (Matrix.of fun a j : Fin b =>
              MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
            MvPolynomial.X a') =
          ∑ a', MvPolynomial.C
            (MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a) *
              Invertible.invOf (Matrix.of fun a j : Fin b =>
                MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
            MvPolynomial.X a' := by
        intro j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a' _
        rw [← mul_assoc, ← map_mul]
      simp_rw [hstep3]
      rw [Finset.sum_comm]
      have hstep4 : ∀ a' : Fin b, (∑ j : Fin b, MvPolynomial.C
            (MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a) *
              Invertible.invOf (Matrix.of fun a j : Fin b =>
                MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
            MvPolynomial.X a') =
          MvPolynomial.C (((Matrix.of fun a j : Fin b =>
            MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) *
            Invertible.invOf (Matrix.of fun a j : Fin b =>
              MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a))) a a') *
            MvPolynomial.X a' := by
        intro a'
        rw [← Finset.sum_mul]
        congr 1
        rw [← map_sum]
        congr 1
      simp_rw [hstep4]
      rw [hLN]
      simp_rw [Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        rw [if_neg (fun h => ha' h.symm)]
        simp
      · simp
    have hleft : ∀ P : MvPolynomial (Fin b) (TauCeti.NovikovSeries K M energy),
        (MvPolynomial.aeval (fun k : Fin n => ∑ j : Fin b,
          if (e j : Fin n) = k then
            ∑ a', MvPolynomial.C
              (Invertible.invOf (Matrix.of fun a j : Fin b =>
                MvPowerSeries.coeff (Finsupp.single (e j) 1) (τ a)) j a') *
              MvPolynomial.X a' else 0))
          ((MvPolynomial.aeval (fun a : Fin b =>
            ∑ k : Fin n, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
              MvPolynomial.X k)) P) = P := by
      intro P
      rw [MvPolynomial.comp_aeval_apply]
      simp_rw [hu]
      exact MvPolynomial.aeval_X_left_apply P
    have hl : ∀ a : Fin b, MvPowerSeries.homogeneousComponent 1 (η a) =
        ↑(∑ k : Fin n, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
          MvPolynomial.X k : MvPolynomial (Fin n) (TauCeti.NovikovSeries K M energy)) := by
      intro a
      refine MvPowerSeries.ext ?_
      intro d
      rw [MvPowerSeries.coeff_homogeneousComponent, MvPolynomial.coeff_coe,
        MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
      by_cases hd : d.degree = 1
      · have hmem : d ∈ Set.range (fun a : Fin n => Finsupp.single a (1 : ℕ)) := by
          rw [Finsupp.range_single_one]
          exact hd
        obtain ⟨k, hk⟩ := hmem
        have hk' : Finsupp.single k (1 : ℕ) = d := hk
        rw [if_pos hd, Finset.sum_eq_single k]
        · rw [if_pos hk', hk']
        · intro k' _ hkk
          rw [if_neg (fun h => hkk (by
            rw [← hk'] at h
            rcases (Finsupp.single_eq_single_iff k' k 1 1).mp h with ⟨hk'k, -⟩ | ⟨h10, -⟩
            · exact hk'k
            · exact absurd h10 one_ne_zero))]
        · simp
      · rw [if_neg hd]
        symm
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg]
        intro h
        exact hd (by rw [← h]; exact Finsupp.degree_single k 1)
    obtain ⟨d₀, hd₀⟩ : ∃ d : Fin b →₀ ℕ, MvPowerSeries.coeff d H ≠ 0 := by
      by_contra h
      push_neg at h
      exact hH0 (MvPowerSeries.ext fun d => by simp [h d])
    have hord : H.order ≤ (d₀.degree : WithTop ℕ) := MvPowerSeries.order_le hd₀
    have htop : H.order ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hord
    obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨⟨d, hd, hddeg⟩, -⟩ := (MvPowerSeries.order_eq_nat).mp hn₀.symm
    have hP : MvPowerSeries.homogeneousComponentPolynomial n₀ H ≠ 0 := by
      intro hP0
      have hz : MvPowerSeries.homogeneousComponent n₀ H = 0 := by
        rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, hP0]
        rfl
      have hcd := congrArg (MvPowerSeries.coeff d) hz
      rw [MvPowerSeries.coeff_homogeneousComponent, if_pos hddeg] at hcd
      simp at hcd
      exact hd hcd
    have key := MvPowerSeries.homogeneousComponent_subst_eq_coe_aeval hn₀.le hη0 hl
    rw [hH] at key
    have hz0 : MvPowerSeries.homogeneousComponent n₀
        (0 : MvPowerSeries (Fin n) (TauCeti.NovikovSeries K M energy)) = 0 := by
      refine MvPowerSeries.ext ?_
      intro d
      simp
    rw [hz0] at key
    have hA0 : (MvPolynomial.aeval (fun a : Fin b =>
        ∑ k : Fin n, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single k 1) (η a)) *
          MvPolynomial.X k)) (MvPowerSeries.homogeneousComponentPolynomial n₀ H) = 0 :=
      MvPolynomial.coe_inj.mp key.symm
    have hlast := hleft (MvPowerSeries.homogeneousComponentPolynomial n₀ H)
    rw [hA0, map_zero] at hlast
    exact hP hlast.symm
  have hsub' : MvPowerSeries.subst η (F - G) = 0 := by
    rw [MvPowerSeries.subst_sub hsub]
    rw [hFG, sub_self]
  exact sub_eq_zero.mp (hker _ hsub')

end HodgeAtoms
