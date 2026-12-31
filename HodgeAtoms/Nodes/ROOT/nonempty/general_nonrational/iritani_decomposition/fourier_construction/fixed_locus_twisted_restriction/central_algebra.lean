module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_phi_chern_todd
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack QRR SchemeEtaleZariski

/-- One commutative algebra of total Chern operators computes all characters
of the chosen two-term resolutions on the central stack. -/
theorem bigJFixed_central_algebra (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (U : StableMapUniversalCurve F n β)
    (R : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (x : (stableMapDMRealization F n β).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    ∃ (B : Subalgebra ℚ (Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup M.X d)))
      (_hc : IsMulCommutative B)
      (a : ∀ α, Fin (R α).rankA → B) (b : ∀ α, Fin (R α).rankB → B),
      (∀ α i, (a α i).val = chernOperationTotal M hM (R α).EA _ (R α).rank_A (i.val+1)) ∧
      (∀ α i, (b α i).val = chernOperationTotal M hM (R α).EB _ (R α).rank_B (i.val+1)) ∧
      ∀ α k, stableMapIndexChernCharacterTotal n β
        ((normalChartEtaleModule F.scheme).obj (V α).obj)
        (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k =
        (MvPolynomial.aeval (a α) (TauCeti.chernCharacterPolynomial (R α).rankA k) : B).val -
         (MvPolynomial.aeval (b α) (TauCeti.chernCharacterPolynomial (R α).rankB k) : B).val := by
  intro M hM
  let E := Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup M.X d)
  let S : Set E := {f | ∃ (P : StackFiniteLocallyFreeModule M.X) (r : ℕ)
    (h : ∀ z y, (P.pullback z).rank y = r) (i : ℕ), f = chernOperationTotal M hM P r h i}
  let B := Algebra.adjoin ℚ S
  have hc : IsMulCommutative B := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨P,r,h,i,rfl⟩ _ ⟨Q,s,g,j,rfl⟩ _
    exact chernOperationTotal_commute M hM P Q r s h g i j
  let c (P : StackFiniteLocallyFreeModule M.X) (r : ℕ)
      (h : ∀ z y, (P.pullback z).rank y = r) (i : Fin r) : B :=
    ⟨chernOperationTotal M hM P r h (i.val+1), Algebra.subset_adjoin ⟨P,r,h,i.val+1,rfl⟩⟩
  refine ⟨B,hc,fun α => c (R α).EA _ (R α).rank_A,fun α => c (R α).EB _ (R α).rank_B,
    fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro α k
  have calcCh (P : StackFiniteLocallyFreeModule M.X) (r : ℕ)
      (h : ∀ z y, (P.pullback z).rank y = r) :=
    congrArg (PowerSeries.coeff k) (grrPhi_chernTodd hM P r h B (c P r h) (fun _ => rfl)).1
  have ha := calcCh (R α).EA _ (R α).rank_A
  have hb := calcCh (R α).EB _ (R α).rank_B
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk] at ha hb
  refine ((bigJFixed_moving_index F n β V U R x t α).2 k).trans ?_
  apply DirectSum.linearMap_ext
  intro d
  apply LinearMap.ext
  intro γ
  have h₁ := LinearMap.congr_fun ha (DirectSum.lof ℚ ℤ (fun i => rationalChowGroup M.X i) d γ)
  have h₂ := LinearMap.congr_fun hb (DirectSum.lof ℚ ℤ (fun i => rationalChowGroup M.X i) d γ)
  rw [grrPhi_coeff_lof] at h₁ h₂
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, DirectSum.toModule_lof]
  exact congrArg₂ (· - ·) h₁ h₂
end HodgeAtoms
