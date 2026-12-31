module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation

public section

namespace HodgeAtoms.Stack

open Stacks.Chow

universe u

/-- A comparison taking one Chern step to multiplication by the corresponding
generator takes every monomial in the stable range to its iterated cap. -/
theorem productProj_monomial_transport (K : Type u) [Field K] (n r : ℕ)
    {A V : Type*} [CommMonoid A] (t : Fin r → A) (L : A → V)
    (D : ℤ) (F : ∀ d, chowGroup (fieldChowSituation K) (sX_r K n r) d → V)
    (step : ∀ (j : Fin r) (d : ℤ), D ≤ d →
      ∀ (x : chowGroup (fieldChowSituation K) (sX_r K n r) (d + 1)) (a : A),
      L a = F (d + 1) x →
      L (t j * a) = F d ((invCap (fieldChowSituation K) (sX_r K n r)
        (productProjLine K n r j)).capOnChow (fieldChowSituation K) (sX_r K n r) d x))
    (z : chowGroup (fieldChowSituation K) (sX_r K n r) ((r * n : ℕ) : ℤ))
    (hz : L 1 = F _ z) (α : Fin r → ℕ)
    (hα : D ≤ ((r * n : ℕ) : ℤ) - ∑ j, (α j : ℤ)) :
    L (∏ j, t j ^ α j) = F _ (monomialCap K n r α z) := by
  have castF {a b : ℤ} (h : a = b)
      (x : chowGroup (fieldChowSituation K) (sX_r K n r) a) :
      F b (chowGroupCast (fieldChowSituation K) (sX_r K n r) h x) = F a x := by
    subst b
    rw [chowGroupCast_rfl]
  have power (j : Fin r) (s : ℕ) (a m : ℤ) (h : a = m + s) (hm : D ≤ m)
      (x : chowGroup (fieldChowSituation K) (sX_r K n r) a)
      (y : A) (hy : L y = F a x) :
      L (t j ^ s * y) = F m (capPow (fieldChowSituation K) (sX_r K n r)
        (invCap (fieldChowSituation K) (sX_r K n r) (productProjLine K n r j))
        s a m h x) := by
    induction s generalizing a y with
    | zero => rw [pow_zero, one_mul, capPow_zero_apply, castF, hy]
    | succ s ih =>
      rw [pow_succ, mul_assoc, capPow_succ_apply]
      apply ih
      apply step j (a - 1) (by omega)
      rw [castF, hy]
  have aux (l : List (Fin r)) (hl : D ≤ ((r * n : ℕ) : ℤ) -
      (l.map (fun j => (α j : ℤ))).sum) :
      L (l.map (fun j => t j ^ α j)).prod =
        F _ (monomialCapAux K n r α l ((r * n : ℕ) : ℤ) z) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, monomialCapAux_nil,
        AddEquiv.coe_toAddMonoidHom, castF, hz]
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons] at hl
      simp only [List.map_cons, List.prod_cons, monomialCapAux_cons,
        AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, castF]
      exact power j (α j) _ _ _ (by omega) _ _ (ih (by omega))
  rw [Fin.prod_univ_def]
  rw [Fin.sum_univ_def] at hα
  have h := aux (List.finRange r) hα
  clear aux power step
  cases r with
  | zero =>
    simp only [monomialCap_zero_apply, AddEquiv.coe_toAddMonoidHom, castF]
    simpa using hz
  | succ r =>
    rw [List.finRange_succ] at h ⊢
    rw [monomialCap_succ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, castF]
    exact h

end HodgeAtoms.Stack
