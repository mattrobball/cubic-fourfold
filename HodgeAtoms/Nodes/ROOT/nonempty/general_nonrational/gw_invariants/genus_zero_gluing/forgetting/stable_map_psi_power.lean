module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import Mathlib.Analysis.CStarAlgebra.Classes

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The `e`-th power of the `i`-th cotangent class, `ψ_i^e ∩ - : CH_m(M)_ℚ → CH_{m-e}(M)_ℚ`,
on the rational Chow groups of `M = M_{0,n}(Y, β)`: the `e`-fold iterate of the first Chern
class operation of the marked cotangent line `L_i = σ_i^* Ω_{U/M}` of the chosen presentation
`chosenStableMapMarkedCotangentPresentation`. By `stableMapPsiPower_independent` any two
presentations give isomorphic cotangent lines and hence the same operation, so the choice of
presentation does not affect the result. -/
@[blueprint "stable_map_psi_power"]
def stableMapPsiPower
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (e : ℕ) (m : ℤ) :
    rationalChowGroup (stableMapDMRealization Y n β).X m →ₗ[ℚ]
      rationalChowGroup (stableMapDMRealization Y n β).X (m - (e : ℤ)) := by
  let M := stableMapDMRealization Y n β
  obtain ⟨_, _, hMft, hMdm, hMsep, _⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M := ⟨hMdm, hMsep, hMft⟩
  letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (stableMapPsiPowerCotangentModule Y n β hMdm
        (chosenStableMapMarkedCotangentPresentation Y n β hMdm) i) :=
    stableMapPsiPowerCotangentModule_isInvertible Y n β hMdm
      (chosenStableMapMarkedCotangentPresentation Y n β hMdm) i
  exact firstChernChowOperationIter M hM
    (stableMapPsiPowerCotangentModule Y n β hMdm
      (chosenStableMapMarkedCotangentPresentation Y n β hMdm) i) e m

end HodgeAtoms.Stack
