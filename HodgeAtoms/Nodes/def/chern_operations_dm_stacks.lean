module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_eq_id_dm_stacks
public import Mathlib.RingTheory.PowerSeries.Inverse

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Chern operations `c_j(F) : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m - j}(Y)_ℚ` on the rational Chow groups
of a separated finite-type Deligne–Mumford stack `Y` over a field `K` for a Cartesian finite
locally free module `F` of constant rank `r ≥ 0`. They are defined by forming the formal power
series `s_t(F) = ∑_{i ≥ 0} s_i(F) t^i` of the Segre operations of `segreOperationsDMStacks` in the
endomorphism ring of `⨁_m CH_m(Y)_ℚ`, taking `c_t(F) := s_t(F)⁻¹`, and extracting the `(m, m - j)`
component of the coefficient of `t^j` in `c_t(F)`. -/
@[blueprint "def.chern_operations_dm_stacks"]
def chernOperationsDMStacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    ∀ (j : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
  let s := (segreOperationsDMStacks Y hY F r hF).2
  let M := DirectSum ℤ (fun d => rationalChowGroup Y.X d)
  let sOp : ℕ → Module.End ℚ M := fun i =>
    DirectSum.toModule ℚ ℤ M (fun m =>
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (i : ℤ))).comp (s i m))
  let sSeries : PowerSeries (Module.End ℚ M) := PowerSeries.mk sOp
  let hUnit : IsUnit sSeries := by
    have mkUnit : ∀ {N : Type _} [AddCommGroup N] [Module ℚ N]
        (f : PowerSeries (Module.End ℚ N)),
        PowerSeries.constantCoeff f = 1 → IsUnit f :=
      fun f hf => PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
    apply mkUnit
    have hs0 : ∀ m : ℤ, s 0 m =
        (by simp : m = m - ((0 : ℕ) : ℤ)) ▸
          (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m) := by
      intro m
      cases r with
      | zero =>
        dsimp only [s, segreOperationsDMStacks]
      | succ r' =>
        exact segreZero_eq_id_dm_stacks Y hY F (r' + 1) (Nat.succ_pos r') hF m
    change sOp 0 = 1
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro x
    change DirectSum.toModule ℚ ℤ M (fun m' =>
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m' - ((0 : ℕ) : ℤ))).comp (s 0 m'))
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m x
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, hs0 m]
    have hcast : ∀ (m' : ℤ) (hm : m = m'),
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m'
          ((hm ▸ (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m) :
            rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m') x) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m x := by
      rintro _ rfl
      rfl
    exact hcast (m - ((0 : ℕ) : ℤ)) (by simp)
  let cSeries : PowerSeries (Module.End ℚ M) := ↑hUnit.unit⁻¹
  fun j m =>
    (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
      ((PowerSeries.coeff j cSeries).comp
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m))

end HodgeAtoms.Stack
