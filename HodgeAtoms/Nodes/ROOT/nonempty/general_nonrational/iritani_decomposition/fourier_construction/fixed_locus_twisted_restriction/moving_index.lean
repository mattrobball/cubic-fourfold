module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR SchemeEtaleZariski

/-- Compute both the Euler exponent and all positive character operations
on the same chosen resolutions of the moving summands at a fixed vertex. -/
theorem bigJFixed_moving_index (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (U : StableMapUniversalCurve F n β)
    (R : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj))
    (x : (stableMapDMRealization F n β).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) (α : W) :
    let M := stableMapDMRealization F n β
    let ch := (dmStackChernCharacter M (stableMapDMRealization_dm F n β)).1
    let total (k : ℕ) (f : ∀ d : ℤ, rationalChowGroup M.X d →ₗ[ℚ]
        rationalChowGroup M.X (d - (k : ℤ))) :=
      DirectSum.toModule ℚ ℤ (DirectSum ℤ fun d => rationalChowGroup M.X d) fun d =>
        (DirectSum.lof ℚ ℤ (fun e => rationalChowGroup M.X e) (d - (k : ℤ))).comp (f d)
    (((R α).EA.pullback x).rank t : ℤ) - ((R α).EB.pullback x).rank t =
        stableMapIndexVirtualRank F n β (V α) ∧
      ∀ k : ℕ, stableMapIndexChernCharacterTotal n β
        ((normalChartEtaleModule F.scheme).obj (V α).obj)
        (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k =
          total k (ch (R α).EA (R α).rankA (R α).rank_A k) -
          total k (ch (R α).EB (R α).rankB (R α).rank_B k) := by
  refine ⟨stableMapIndexVirtualRank_eq_fiberRank F n β (V α) U _ (R α) x t, fun k => ?_⟩
  apply DirectSum.linearMap_ext
  intro d
  apply LinearMap.ext
  intro γ
  have h := stableMapIndexChernCharacter_eq U _
    (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) (R α) k d
  simp only [LinearMap.comp_apply, stableMapIndexChernCharacterTotal_lof, h,
    (R α).chernCharacter_def, LinearMap.sub_apply, map_sub, DirectSum.toModule_lof]

end HodgeAtoms
