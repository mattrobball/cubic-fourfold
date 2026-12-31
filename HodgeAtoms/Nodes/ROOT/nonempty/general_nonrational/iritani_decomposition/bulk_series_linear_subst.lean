module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.monomial_linear_expand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.api
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

public section

namespace HodgeAtoms

/-- Linear change of bulk arguments in `IsBulkSeriesValue`: if `y₁` is the value of `x` at the
linearly transformed bulk arguments `i ↦ ∑ j, U i j • β j` and `y₂` is the value of the
linearly substituted coefficient family `x'` at `β` (in a Hausdorff topological algebra `T` where
`lc` is `ℂ`-linear and separates bulk-free elements), then `y₁ = y₂`. -/
theorem IsBulkSeriesValue.eq_of_linear_subst
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T] [T2Space T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {lc : C → ℤ → ℤ → T → ℂ} (hlc_lin : ∀ c k ζ, IsLinearMap ℂ (lc c k ζ))
    (hlc_ext : ∀ u v : T, (∀ k, ops.bulkDerivative k u = 0) → (∀ k, ops.bulkDerivative k v = 0) →
      (∀ c k ζ, lc c k ζ u = lc c k ζ v) → u = v)
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    {p : K → ZMod 2} {curve : D → C} {β : K → T}
    (hcomm : ∀ i j, β i * β j = (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (β j * β i))
    (hsq : ∀ i, p i = 1 → β i * β i = 0)
    {U : Matrix K K ℂ}
    {x x' : D → (K →₀ ℕ) → ℤ → ℤ → ℂ}
    (hcoeff : ∀ d m k ζ, x' d m k ζ =
      ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree m),
        ((((n.support.sort).map fun i =>
            (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) *
          x d n k ζ)
    {y₁ y₂ : T}
    (h₁ : IsBulkSeriesValue ops lc curve (fun i => ∑ j, U i j • β j) x y₁)
    (h₂ : IsBulkSeriesValue ops lc curve β x' y₂) : y₁ = y₂ := by
  classical
  obtain ⟨lam₁, h0₁, h1₁, hsum₁⟩ := (isBulkSeriesValue_iff ops lc curve _ x y₁).mp h₁
  obtain ⟨lam₂, h0₂, h1₂, hsum₂⟩ := (isBulkSeriesValue_iff ops lc curve β x' y₂).mp h₂
  let fiber (b : D × ℕ) :=
    {n : K →₀ ℕ // n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) b.2}
  let e : ((b : D × ℕ) × fiber b) ≃ D × (K →₀ ℕ) :=
    { toFun := fun ⟨⟨d', _⟩, ⟨n, _⟩⟩ => (d', n)
      invFun := fun ⟨d', n⟩ => ⟨⟨d', n.degree⟩, ⟨n, by
        rw [Finset.mem_finsuppAntidiag']
        exact ⟨rfl, Finset.subset_univ _⟩⟩⟩
      left_inv := by
        rintro ⟨⟨d', r⟩, ⟨n, hn⟩⟩
        have hr : n.degree = r := (Finset.mem_finsuppAntidiag'.mp hn).1
        subst hr
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hfib₁ : HasSum (fun dr : D × ℕ =>
      ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2,
        lam₁ (dr.1, n) * ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod) y₁ := by
    have h := (e.hasSum_iff.mpr hsum₁).sigma_of_finite
    refine h.congr_fun fun dr => ?_
    exact (Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2)
      (fun n => lam₁ (dr.1, n) * ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod)).symm
  have hfib₂ : HasSum (fun dr : D × ℕ =>
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2,
        lam₂ (dr.1, m) * ((m.support.sort).map fun i => β i ^ m i).prod) y₂ := by
    have h := (e.hasSum_iff.mpr hsum₂).sigma_of_finite
    refine h.congr_fun fun dr => ?_
    exact (Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2)
      (fun m => lam₂ (dr.1, m) * ((m.support.sort).map fun i => β i ^ m i).prod)).symm
  have hfib_eq : ∀ dr : D × ℕ,
      (∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2,
        lam₁ (dr.1, n) * ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod) =
      (∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) dr.2,
        lam₂ (dr.1, m) * ((m.support.sort).map fun i => β i ^ m i).prod) := by
    rintro ⟨d₀, r⟩
    have hexp : ∀ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) r,
        lam₁ (d₀, n) * ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod =
          ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) r,
            (((((n.support.sort).map fun i =>
              (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) •
              lam₁ (d₀, n)) * ((m.support.sort).map fun j => β j ^ m j).prod := by
      intro n hn
      have hdeg : n.degree = r := (Finset.mem_finsuppAntidiag'.mp hn).1
      rw [orderedMonomial_linear_expand p β hcomm hsq U n, hdeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_mul]
    congr 1
    let lam' : T := ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) r,
      ((((n.support.sort).map fun i =>
        (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) •
        lam₁ (d₀, n)
    have hdegm : m.degree = r := (Finset.mem_finsuppAntidiag'.mp hm).1
    refine hlc_ext lam' (lam₂ (d₀, m)) ?_ (h0₂ (d₀, m)) ?_
    · intro k
      rw [map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [map_smul, h0₁ (d₀, n) k, smul_zero]
    · intro c k ζ
      let Lc : T →ₗ[ℂ] ℂ := (hlc_lin c k ζ).mk'
      change Lc lam' = Lc (lam₂ (d₀, m))
      rw [map_sum]
      have hLHS : ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) r,
          Lc (((((n.support.sort).map fun i =>
            (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) •
            lam₁ (d₀, n)) =
          ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) r,
            ((((n.support.sort).map fun i =>
              (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) *
              lc c k ζ (lam₁ (d₀, n)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, smul_eq_mul]
        rfl
      rw [hLHS]
      change _ = lc c k ζ (lam₂ (d₀, m))
      rw [h1₂ (d₀, m) c k ζ]
      by_cases hc : c = curve d₀
      · simp only [hc, ↓reduceIte]
        rw [hcoeff d₀ m k ζ, hdegm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [h1₁ (d₀, n) (curve d₀) k ζ]
        simp
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [h1₁ (d₀, n) c k ζ]
        simp [hc]
  exact hfib₁.unique (hfib₂.congr_fun fun dr => hfib_eq dr)

end HodgeAtoms
