module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_weights
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total_commute
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack QRR SchemeEtaleZariski

/-- The ordinary twisting coefficients are the quotient of the rescaled
total Chern series for the chosen stable-map resolutions. -/
theorem bigJFixed_central_ratio (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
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
      ∃ P : PowerSeries B,
        (∀ j, (PowerSeries.coeff j P).val = qrrTwistingOperationTotal n β W hw V j) ∧
        let u := fun α : W => algebraMap ℚ B ((α.val : ℚ)⁻¹)
        P * (∏ α, PowerSeries.rescale (u α) (TauCeti.chernSeries (a α))) =
          ∏ α, PowerSeries.rescale (u α) (TauCeti.chernSeries (b α)) := by
  intro M hM
  obtain ⟨B,hc,a,b,ha,hb,hch⟩ := bigJFixed_central_algebra F n β V U R x t
  let ch : W × ℕ → Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup M.X d) :=
    fun p => stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule F.scheme).obj (V p.1).obj)
      (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V p.1)) p.2
  let A := Algebra.adjoin ℚ (Set.range ch)
  have hA : IsMulCommutative A :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  let : CommRing B := { Algebra.semiringToRing ℚ with mul_comm := hc.is_comm.comm }
  let : CommRing A := { Algebra.semiringToRing ℚ with mul_comm := hA.is_comm.comm }
  have sub (y z : B) : (y-z).val = y.val - z.val := by
    change B.val (y-z) = B.val y - B.val z
    exact map_sub B.val y z
  have le : A ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨α,k⟩,rfl⟩
    change stableMapIndexChernCharacterTotal n β _ _ k ∈ B
    rw [hch, ← sub]
    exact (MvPolynomial.aeval (a α) (TauCeti.chernCharacterPolynomial (R α).rankA k) -
      MvPolynomial.aeval (b α) (TauCeti.chernCharacterPolynomial (R α).rankB k) : B).property
  let f := Subalgebra.inclusion le
  let s : W → PowerSeries A := fun α => PowerSeries.mk fun k =>
    if k = 0 then 0
    else ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
      (⟨ch (α, k), Algebra.subset_adjoin ⟨(α, k), rfl⟩⟩ : A)
  refine ⟨B,hc,a,b,ha,hb,PowerSeries.map f.toRingHom
    (∏ α, (PowerSeries.exp ℚ).subst (s α)),?_,?_⟩
  · intro j
    rw [PowerSeries.coeff_map]
    rfl
  apply bigJFixed_central_weights f a b (fun α => (α.val : ℚ)⁻¹) s
    (fun α => by simp [s])
  intro α k
  simp only [s, PowerSeries.coeff_mk]
  split
  · exact map_zero f
  have fs (q : ℚ) (y : A) : f (q • y) = q • f y := rfl
  rw [fs]
  apply congrArg (HSMul.hSMul _)
  apply Subtype.ext
  rw [sub]
  exact hch α k

end HodgeAtoms
