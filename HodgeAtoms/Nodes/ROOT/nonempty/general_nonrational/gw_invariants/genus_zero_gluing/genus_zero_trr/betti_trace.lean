module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_trace
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DiagonalDualBasis
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeCycleClass

public section

open AlgebraicGeometry CategoryTheory Stacks.WeilCohomology

namespace HodgeAtoms

open BettiWeil
open scoped DirectSum

set_option backward.isDefEq.respectTransparency false

/-- The total Weil trace differs from evaluation on the rational fundamental
class by a single change of Tate coordinate raised to the dimension. -/
@[blueprint "HodgeAtoms.trrBetti_trace"]
theorem trrBetti_trace :
    ∃ c : ℚ, c ≠ 0 ∧
    ∀ (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
      [AlgebraicGeometry.IsIntegral X.obj.left]
      [SmoothOfRelativeDimension d X.obj.hom] [AlgebraicGeometry.IsProjective X.obj.hom]
      (hX : IsNonemptyEquidimensional X d) (x : ⨁ n : ℕ, bettiNatPiece X n),
      bettiWeil.toWeilData.traceProj X d hX x =
        c ^ d * ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) (x (2 * d))).hom (rationalFundamentalClass d X.obj) := by
  let e := tateLineCoordinate (Module.finrank_self ℚ)
  let c := bettiCoord (e.symm 1)
  have hc (l : ℚ) : bettiCoord l = c * e l := by
    have he : e l • e.symm 1 = l := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    conv_lhs => rw [← he, map_smul, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨c, by simp [c], ?_⟩
  intro X d _ _ _ hX x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, DirectSum.add_apply, map_add, ← mul_add]; rfl
  | of n α =>
    by_cases hn : n = 2 * d
    · subst n
      rw [DirectSum.of_eq_same, ← bettiWeil_trace_eq_kronecker_fundamentalClass X d hX α,
        bettiWeil.toWeilData.trace_eq_traceProj]
      let z := bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d α
      have he : DirectSum.of (bettiNatPiece X) (2 * d) α =
          c ^ d • (bettiWeil.toWeilData.twCoord X (2 * (d : ℤ)) d z : bettiWeil.toWeilData.H X) := by
        rw [← tateTwistCoordinates_bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d α,
          Stacks.WeilDeRham.tateTwistCoordinates_natCast_of_coord_eq_mul e bettiCoord c hc]
        rfl
      rw [he, map_smul, smul_eq_mul]
    · have hne : (n : ℤ) ≠ 2 * (d : ℤ) := by omega
      rw [bettiWeil.toWeilData.traceProj_of_mem_ne X d hX (of_mem_bettiGrade X n α) hne,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
      simp

end HodgeAtoms
