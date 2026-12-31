module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_ratio.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_product
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack QRR SchemeEtaleZariski

open PowerSeries

/-- The finite Laurent sum of lifted twisted classes clears the normalized
Chern word of the first term of each resolution against the second. -/
theorem bigJFixed_central_corrected (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (U : StableMapUniversalCurve F n β)
    (R : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (x : (stableMapDMRealization F n β).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    ∀ {K N : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup N] [Module K N]
      [Module ℚ N] [IsScalarTower ℚ K N] (u : K)
      (L : ∀ d, rationalChowGroup M.X d →ₗ[ℚ] N) (A C : W → ℕ → Module.End K N),
    (∀ α i, i ≤ (R α).rankA → ∀ d y, A α i (L d y) =
      L (d-i) (chernOperationsDMStacks M hM (R α).EA _ (R α).rank_A i d y)) →
    (∀ α i, i ≤ (R α).rankB → ∀ d y, C α i (L d y) =
      L (d-i) (chernOperationsDMStacks M hM (R α).EB _ (R α).rank_B i d y)) →
    ∀ (l : List W), l.Nodup → l.toFinset = Finset.univ →
    ∀ (m : ℤ) (y : rationalChowGroup M.X m),
    let v := fun α : W => algebraMap ℚ K (α.val : ℚ)⁻¹ * u
    (l.map fun α => ∑ i ∈ Finset.range ((R α).rankA + 1), v α ^ i • A α i).prod
      (∑ j ∈ Finset.range (m.toNat+1), u^j • L (m-j) (qrrTwistingOperation n β W hw V j m y)) =
    (l.map fun α => ∑ i ∈ Finset.range ((R α).rankB + 1), v α ^ i • C α i).prod (L m y) := by
  intro M hM K N _ _ _ _ _ _ u L A C hA hC l hl hall m y v
  obtain ⟨B,hc,a,b,ha,hb,P,hP,ratio⟩ := bigJFixed_central_ratio F n β hw V U R x t
  let : CommRing B := { Algebra.semiringToRing ℚ with mul_comm := hc.is_comm.comm }
  let q := fun α : W => (α.val : ℚ)⁻¹
  let T := fun S : PowerSeries B => ∑ j ∈ Finset.range (m.toNat+1), u^j •
    L (m - (j : ℤ)) (DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) (m-j)
      ((coeff j S).val (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) m y)))
  have h₁ : T 1 = L m y := by
    unfold T
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
      have aux (d : ℤ) (hd : d = m) : L d (DirectSum.component ℚ ℤ
          (fun i => rationalChowGroup M.X i) d (DirectSum.lof ℚ ℤ
          (fun i => rationalChowGroup M.X i) m y)) = L m y := by
        subst d
        rw [DirectSum.component.lof_self]
      exact aux _ (sub_zero m)
    intro j _ hj
    simp [hj]
  have h₂ : T P = ∑ j ∈ Finset.range (m.toNat+1), u^j •
      L (m-j) (qrrTwistingOperation n β W hw V j m y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP, qrrTwistingOperation_def]
    rfl
  have eA := bigJFixed_central_product hM (fun α => (R α).EA) _ (fun α => (R α).rank_A)
    B a ha u q L A hA l hl hall m y P
  have eB := bigJFixed_central_product hM (fun α => (R α).EB) _ (fun α => (R α).rank_B)
    B b hb u q L C hC l hl hall m y 1
  rw [← h₂, ← h₁]
  refine eA.trans (Eq.trans (congrArg T ?_) eB.symm)
  rw [mul_one, mul_comm]
  exact ratio
end HodgeAtoms
