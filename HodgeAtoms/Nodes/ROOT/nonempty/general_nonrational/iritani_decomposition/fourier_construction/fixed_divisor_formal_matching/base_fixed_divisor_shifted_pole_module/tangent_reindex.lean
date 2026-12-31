module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.tangent_transport

public section

namespace HodgeAtoms

/-- Transport a subgroup property of tangent coefficients along independent
reindexings of the bulk coordinates and input directions. -/
theorem fundamentalSolutionTangentCoefficient_mem_reindex
    {A H D J I K L : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J] [LinearOrder I]
    (e : J ≃ I) (eb : K ≃ L) (pairing : H ≃ₗ[A] Module.Dual A H)
    (bulkJ : J → H) (bulkI : I → H) (hbulk : ∀ j, bulkI (e j) = bulkJ j)
    (oddJ : J → Bool) (oddI : I → Bool) (hodd : ∀ j, oddI (e j) = oddJ j)
    (cor : D → ℕ → List H → Module.Dual A H)
    (bJ : K → H) (bI : L → H) (boJ : K → Bool) (boI : L → Bool)
    (hb : ∀ k, bI (eb k) = bJ k) (hbo : ∀ k, boI (eb k) = boJ k)
    (S : AddSubgroup (ℤ → H))
    (h : ∀ p d m, fundamentalSolutionTangentCoefficient pairing bulkJ oddJ cor bJ boJ p d m ∈ S)
    (p : D → (I →₀ ℕ) → ((L × ℕ) →₀ A)) (d : D) (m : I →₀ ℕ) :
    fundamentalSolutionTangentCoefficient pairing bulkI oddI cor bI boI p d m ∈ S := by
  classical
  by_cases hm : ∀ i, oddI i = true → m i ≤ 1
  · let v := Finsupp.equivMapDomain e.symm m
    have hv : v.mapDomain e = m := by
      rw [← Finsupp.equivMapDomain_eq_mapDomain]
      ext i
      simp [v, Finsupp.equivMapDomain_apply]
    have hv' : ∀ j, oddJ j = true → v j ≤ 1 := by
      intro j hj
      rw [show v j = m (e j) from Finsupp.equivMapDomain_symm_apply e m j]
      exact hm _ ((hodd j).trans hj)
    let E := eb.prodCongr (Equiv.refl ℕ)
    let q := fun x (w : J →₀ ℕ) => Finsupp.equivMapDomain E.symm (p x (w.mapDomain e))
    have hq : ∀ x w, p x (w.mapDomain e) = Finsupp.equivMapDomain E (q x w) := by
      intro x w
      ext a
      simp [q, Finsupp.equivMapDomain_apply]
    let twist := fun x w => ((monomialEpsilonSign e oddI w : ℤ) : A) • q x w
    have he : fundamentalSolutionTangentCoefficient pairing bulkI oddI cor bI boI p d m =
        (monomialEpsilonSign e oddI v : ℤ) •
          fundamentalSolutionTangentCoefficient pairing bulkJ oddJ cor bJ boJ twist d v := by
      funext i
      have ht := fundamentalSolutionTangentCoefficient_transport e eb pairing bulkJ bulkI
        hbulk oddJ oddI hodd cor bJ bI boJ boI hb hbo q p hq d v i hv'
      rw [hv, Int.cast_smul_eq_zsmul] at ht
      exact ht
    rw [he]
    exact S.zsmul_mem (h twist d v) _
  · have he : fundamentalSolutionTangentCoefficient pairing bulkI oddI cor bI boI p d m = 0 :=
      funext fun i => fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree
        pairing bulkI oddI cor bI boI p d m i hm
    rw [he]
    exact S.zero_mem

end HodgeAtoms
