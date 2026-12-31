module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total_commute
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Topology.Compactness.Paracompact

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

variable {Y : SmoothProjectiveComplexVariety}

/-- The twisting operation `c_j(Rπ_* f^* V)` of `V = ⨁_α V_α`, graded by the finite set `W` of
nonzero integers `α`, as an endomorphism of `⨁_m CH_m(M)_ℚ` for `M = M_{0,n}(Y, β)`: the coefficient
of `u^j` in `∏_α exp(∑_{k ≥ 1} (-1)^k (k - 1)! α^{-k} u^k ch_k(Rπ_* f^* V_α))`. The operations
`ch_k(Rπ_* f^* V_α)` commute, so the product and the exponentials are taken over the commutative
subalgebra which they generate. -/
@[blueprint "qrr_twisting_operation_total"]
def qrrTwistingOperationTotal (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (_hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
  let ch : W × ℕ →
      Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
    fun p => stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule Y.scheme).obj (V p.1).obj)
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V p.1)) p.2
  let A := Algebra.adjoin ℚ (Set.range ch)
  have hA : IsMulCommutative A :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  letI : CommRing A := { Algebra.semiringToRing ℚ with mul_comm := hA.is_comm.comm }
  let s : W → PowerSeries A := fun α => PowerSeries.mk fun k =>
    if k = 0 then 0
    else ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
      (⟨ch (α, k), Algebra.subset_adjoin ⟨(α, k), rfl⟩⟩ : A)
  ((PowerSeries.coeff j (∏ α : W, (PowerSeries.exp ℚ).subst (s α)) : A) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m))

end HodgeAtoms.Stack
