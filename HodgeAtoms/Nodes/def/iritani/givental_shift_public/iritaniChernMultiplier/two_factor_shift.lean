module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle

public section

namespace HodgeAtoms

/-- Let `τ a` be translations of a ring, additive in `a`, and let `u`, `v` be two families of
central units whose index `τ a` moves by `a` and by `-a`. The operators
`S b y = m_u(b) m_v(-b) τ_b(y)`, with `m` the Chern multipliers, satisfy `S 0 = 1`,
`S 1 (S b y) = S (b + 1) y`, and `u_1 · S 1 y = v_0 · τ_1 y`. -/
@[blueprint "iritani_chern_multiplier_two_factor_shift"]
theorem iritaniChernMultiplier_twoFactor_shift {B : Type*} [Ring B] (τ : ℤ → B →+* B)
    (h0 : ∀ x, τ 0 x = x) (hadd : ∀ a b x, τ a (τ b x) = τ (a + b) x)
    (u v : ℤ → (Subring.center B)ˣ) (hu : ∀ a c, τ a (u c).1.1 = (u (c + a)).1.1)
    (hv : ∀ a c, τ a (v c).1.1 = (v (c - a)).1.1) :
    let S (b : ℤ) (y : B) : B :=
      (iritaniChernMultiplier u b * iritaniChernMultiplier v (-b)).1.1 * τ b y
    (∀ y, S 0 y = y) ∧ (∀ b y, S 1 (S b y) = S (b + 1) y) ∧
      ∀ y, (u 1).1.1 * S 1 y = (v 0).1.1 * τ 1 y := by
  intro S
  have hS (b : ℤ) (y : B) : S b y = (iritaniChernMultiplier u b).1.1 *
      ((iritaniChernMultiplier v (-b)).1.1 * τ b y) := mul_assoc _ _ _
  have hone (w : ℤ → (Subring.center B)ˣ) : (iritaniChernMultiplier w 0).1.1 = 1 := rfl
  have hcomm (q : ℤ) (x : B) : (iritaniChernMultiplier v q).1.1 * x =
      x * (iritaniChernMultiplier v q).1.1 :=
    (Subring.mem_center_iff.mp (iritaniChernMultiplier v q).1.2 x).symm
  have hcu (b : ℤ) := iritaniChernMultiplier_cocycle u (τ 1) 1 (fun c => hu 1 c) b
  have hcv (b : ℤ) := iritaniChernMultiplier_cocycle v (τ 1) (-1)
    (fun c => (hv 1 c).trans (congrArg (fun q => (v q).1.1) (sub_eq_add_neg c 1))) b
  have hunit (c : ℤ) : IsUnit (u c).1.1 := (u c).isUnit.map (Subring.center B).subtype
  have hunitv (c : ℤ) : IsUnit (v c).1.1 := (v c).isUnit.map (Subring.center B).subtype
  refine ⟨fun y => ?_, fun b y => ?_, fun y => ?_⟩
  · rw [hS, neg_zero, hone, hone, one_mul, one_mul, h0]
  · rw [hS 1, hS b, hS (b + 1), map_mul, map_mul, hadd, add_comm b 1, ← hcu b,
      show (-(1 + b) : ℤ) = -1 + -b by ring, ← hcv (-b)]
    simp only [← mul_assoc]
    rw [mul_assoc (iritaniChernMultiplier u 1).1.1 _ (τ 1 (iritaniChernMultiplier u b).1.1), hcomm]
    simp only [← mul_assoc]
  · have h1 : (u 1).1.1 * (iritaniChernMultiplier u 1).1.1 = 1 := by
      have hd : iritaniChernMultiplier u 1 = (∏ c ∈ Finset.Ioc (0 : ℤ) 1, u c)⁻¹ := rfl
      have hs : Finset.Ioc (0 : ℤ) 1 = {1} := rfl
      rw [hd, hs, Finset.prod_singleton]
      exact congrArg (fun w : (Subring.center B)ˣ => w.1.1) (mul_inv_cancel (u 1))
    have h2 : (iritaniChernMultiplier v (-1)).1.1 = (v 0).1.1 := by
      have hd : iritaniChernMultiplier v (-1) = ∏ c ∈ Finset.Ioc (-1 : ℤ) 0, v c := rfl
      have hs : Finset.Ioc (-1 : ℤ) 0 = {0} := rfl
      rw [hd, hs, Finset.prod_singleton]
    rw [hS, h2, ← mul_assoc, h1, one_mul]

end HodgeAtoms
