module
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Group.Commute.Units

public section
namespace HodgeAtoms
local notation "E" => Module.End

/-- When the weight products split into the two projected products, the
three corrected cycles with their descendant caps are obtained by the
same two pairs of operators on the original cycles. -/
theorem bigJFixed_corrected_pair {K M N P : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (U : Subalgebra K (E K M × E K N)) (V : Subalgebra K (E K M × E K P))
    (a : (E K M)ˣ) (b : (E K N)ˣ) (c : (E K M)ˣ) (d : (E K P)ˣ)
    (i : E K M) (j : E K N) (k : E K M) (l : E K P)
    (ha : (↑a⁻¹, ↑b⁻¹) ∈ U) (hc : (↑c⁻¹, ↑d⁻¹) ∈ V)
    (hi : (i,j) ∈ U) (hk : (k,l) ∈ V)
    (x z : M) (y w : N) (t s : P)
    (hz : (↑c * ↑a : E K M) z = (i * k) x)
    (hw : (b : E K N) w = j y) (hs : (d : E K P) s = l t)
    (A : E K M × E K N) (B : E K M × E K P) (hA : A ∈ U) (hB : B ∈ V)
    (hci : Commute (c : E K M) i)
    (hBa : Commute B.1 (a : E K M)) (hBi : Commute B.1 i) :
    ∃ α ∈ U, ∃ β ∈ V, α.1 (β.1 x) = A.1 (B.1 z) ∧ α.2 y = A.2 w ∧ β.2 t = B.2 s := by
  have step : (↑a⁻¹ * i : E K M) ((↑c⁻¹ * k : E K M) x) = z := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp i,
      ← hci.units_inv_left.eq, mul_apply_eq_comp, ← mul_apply_eq_comp i, ← hz,
      mul_apply_eq_comp, ← mul_apply_eq_comp (↑c⁻¹ : E K M), Units.inv_mul, one_apply_eq_self,
      ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  refine ⟨_, U.mul_mem hA (U.mul_mem ha hi), _, V.mul_mem hB (V.mul_mem hc hk), ?_, ?_, ?_⟩
  · change A.1 ((↑a⁻¹ * i : E K M) (B.1 ((↑c⁻¹ * k : E K M) x))) = _
    rw [← mul_apply_eq_comp (↑a⁻¹ * i : E K M),
      ← (hBa.units_inv_right.mul_right hBi).eq, mul_apply_eq_comp, step]
  · change A.2 ((↑b⁻¹ : E K N) (j y)) = _
    rw [← hw, ← mul_apply_eq_comp (↑b⁻¹ : E K N), Units.inv_mul, one_apply_eq_self]
  · change B.2 ((↑d⁻¹ : E K P) (l t)) = _
    rw [← hs, ← mul_apply_eq_comp (↑d⁻¹ : E K P), Units.inv_mul, one_apply_eq_self]

end HodgeAtoms
