module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry_assembly

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms

/-- Relabeling a twisted descendant before evaluation. Keeping the output component
arbitrary avoids transporting Chow classes along an equality of sums of exponents. -/
theorem qrrFlowTwistedDescendant_relabel
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (σ : Equiv.Perm (Fin n))
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r)
    (hPsi : ∀ (i : Fin n) (e : ℕ) (m : ℤ)
      (α : rationalChowGroup (stableMapDMRealization F n β).X m),
      chowProperPushforward ℂ (m - (e : ℤ)) (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper
          (stableMapPsiPower F n β (σ i) e m α) =
        stableMapPsiPower F n β i e m
          (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β)
            (stableMapDMRealization_dm F n β) r hrProper α))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (hIdx : ∀ (α : W) (k : ℕ) (m : ℤ)
      (x : rationalChowGroup (stableMapDMRealization F n β).X m),
      chowProperPushforward ℂ (m - (k : ℤ)) (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper
          (stableMapIndexChernCharacter n β
            ((normalChartEtaleModule F.scheme).obj (V α).obj)
            (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k m x) =
        stableMapIndexChernCharacter n β
          ((normalChartEtaleModule F.scheme).obj (V α).obj)
          (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k m
          (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β)
            (stableMapDMRealization_dm F n β) r hrProper x))
    (b : Fin n → ℕ) (j q : ℕ) (D m : ℤ)
    (z : rationalChowGroup (stableMapDMRealization F n β).X D) :
    let A := fun d => rationalChowGroup (stableMapDMRealization F n β).X d
    let push := fun d : ℤ => chowProperPushforward ℂ d (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r hrProper
    let desc := fun (c : Fin n → ℕ) (x : A D) =>
      DirectSum.component ℚ ℤ A m
        (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (c i)).prod
          (DirectSum.lof ℚ ℤ A D x))
    push (m - (j : ℤ)) (qrrFlowTwistingOperation n β W hW V j q m (desc b z)) =
      qrrFlowTwistingOperation n β W hW V j q m (desc (b ∘ σ) (push D z)) := by
  intro A push desc
  refine (qrrFlowTwistingOperation_pushforward F n β W hW V r hrProper hIdx j q m
    (desc b z)).trans ?_
  apply congrArg (qrrFlowTwistingOperation n β W hW V j q m)
  let P := fun c : Fin n → ℕ =>
    ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (c i)).prod
  let v := DirectSum.lof ℚ ℤ A D z
  have h : DirectSum.lmap push (P b v) = P (b ∘ σ) (DirectSum.lmap push v) :=
    congrArg (fun f : Module.End ℚ (DirectSum ℤ A) => f v)
      (directSumLmap_descendant_relabel F n β σ r hrProper hPsi b)
  have hv : DirectSum.lmap push v = DirectSum.lof ℚ ℤ A D (push D z) :=
    DirectSum.lmap_lof push D z
  rw [hv] at h
  exact (DirectSum.lmap_apply push (P b v) m).symm.trans
    (congrArg (DirectSum.component ℚ ℤ A m) h)

end HodgeAtoms
