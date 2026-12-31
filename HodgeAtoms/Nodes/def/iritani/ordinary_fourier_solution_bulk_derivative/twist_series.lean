module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- The data of a signed convolution ring on an additive monoid: a submonoid whose elements have
finitely many decompositions into two of its elements, a sign that is multiplicative in both
arguments, and a set of admissible elements which contains all left summands of its elements. -/
structure TwistData (G : Type*) [AddCommMonoid G] where
  /-- the elements on which series may be supported -/
  K : AddSubmonoid G
  /-- the decompositions of an element into two elements of `K` -/
  anti : G → Finset (G × G)
  mem_anti : ∀ s p, p ∈ anti s ↔ p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 + p.2 = s
  /-- the admissible elements -/
  good : G → Prop
  good_zero : good 0
  good_left : ∀ a b, good (a + b) → good a
  /-- the sign -/
  sgn : G → G → ℂ
  sgn_add_left : ∀ a b c, sgn (a + b) c = sgn a c * sgn b c
  sgn_add_right : ∀ a b c, sgn a (b + c) = sgn a b * sgn a c
  sgn_zero_left : ∀ c, sgn 0 c = 1
  sgn_zero_right : ∀ c, sgn c 0 = 1

/-- Series with complex coefficients on the admissible elements of the submonoid. -/
@[ext] structure TwistSeries {G : Type*} [AddCommMonoid G] (T : TwistData G) where
  /-- the coefficients -/
  coeff : G → ℂ
  coeff_eq_zero : ∀ s, ¬ (s ∈ T.K ∧ T.good s) → coeff s = 0

namespace TwistSeries

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}

theorem good_right {a b : G} (h : T.good (a + b)) : T.good b :=
  T.good_left b a (add_comm a b ▸ h)

instance : Zero (TwistSeries T) := ⟨⟨fun _ => 0, fun _ _ => rfl⟩⟩
instance : Add (TwistSeries T) :=
  ⟨fun f g => ⟨fun s => f.coeff s + g.coeff s, fun s h => by
    rw [f.coeff_eq_zero s h, g.coeff_eq_zero s h, add_zero]⟩⟩
instance : Neg (TwistSeries T) :=
  ⟨fun f => ⟨fun s => - f.coeff s, fun s h => by rw [f.coeff_eq_zero s h, neg_zero]⟩⟩
instance : SMul ℂ (TwistSeries T) :=
  ⟨fun c f => ⟨fun s => c * f.coeff s, fun s h => by rw [f.coeff_eq_zero s h, mul_zero]⟩⟩
instance : One (TwistSeries T) :=
  ⟨⟨fun s => if s = 0 then 1 else 0, fun s h => if_neg fun h0 =>
    h (by rw [h0]; exact ⟨T.K.zero_mem, T.good_zero⟩)⟩⟩
instance : Mul (TwistSeries T) :=
  ⟨fun f g => ⟨fun s => if s ∈ T.K ∧ T.good s then
      ∑ p ∈ T.anti s, T.sgn p.1 p.2 * f.coeff p.1 * g.coeff p.2 else 0, fun _ h => if_neg h⟩⟩

@[simp] theorem coeff_zero (s : G) : (0 : TwistSeries T).coeff s = 0 := rfl
@[simp] theorem coeff_add (f g : TwistSeries T) (s : G) :
    (f + g).coeff s = f.coeff s + g.coeff s := rfl
@[simp] theorem coeff_neg (f : TwistSeries T) (s : G) : (-f).coeff s = - f.coeff s := rfl
@[simp] theorem coeff_smul (c : ℂ) (f : TwistSeries T) (s : G) :
    (c • f).coeff s = c * f.coeff s := rfl
theorem coeff_one (s : G) : (1 : TwistSeries T).coeff s = if s = 0 then 1 else 0 := rfl

theorem coeff_mul (f g : TwistSeries T) {s : G} (hs : s ∈ T.K ∧ T.good s) :
    (f * g).coeff s = ∑ p ∈ T.anti s, T.sgn p.1 p.2 * f.coeff p.1 * g.coeff p.2 :=
  if_pos hs

/-- Series agree when their coefficients agree on the admissible elements of the submonoid. -/
theorem ext_of_mem {f g : TwistSeries T}
    (h : ∀ s, s ∈ T.K → T.good s → f.coeff s = g.coeff s) : f = g := by
  refine TwistSeries.ext (funext fun s => ?_)
  by_cases hs : s ∈ T.K ∧ T.good s
  · exact h s hs.1 hs.2
  · rw [f.coeff_eq_zero s hs, g.coeff_eq_zero s hs]

instance : AddCommGroup (TwistSeries T) where
  add_assoc f g h := ext_of_mem fun s _ _ => add_assoc _ _ _
  zero_add f := ext_of_mem fun s _ _ => zero_add _
  add_zero f := ext_of_mem fun s _ _ => add_zero _
  add_comm f g := ext_of_mem fun s _ _ => add_comm _ _
  neg_add_cancel f := ext_of_mem fun s _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (TwistSeries T) where
  one_smul f := ext_of_mem fun s _ _ => one_mul _
  mul_smul a b f := ext_of_mem fun s _ _ => mul_assoc _ _ _
  smul_zero a := ext_of_mem fun s _ _ => mul_zero _
  smul_add a f g := ext_of_mem fun s _ _ => mul_add _ _ _
  add_smul a b f := ext_of_mem fun s _ _ => add_mul _ _ _
  zero_smul f := ext_of_mem fun s _ _ => zero_mul _

protected theorem mul_assoc' (f g h : TwistSeries T) : f * g * h = f * (g * h) := by
  refine ext_of_mem fun s hK hg => ?_
  have hL : (f * g * h).coeff s = ∑ x ∈ (T.anti s).sigma (fun p => T.anti p.1),
      T.sgn x.1.1 x.1.2 * (T.sgn x.2.1 x.2.2 * f.coeff x.2.1 * g.coeff x.2.2) *
        h.coeff x.1.2 := by
    rw [coeff_mul _ _ ⟨hK, hg⟩, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    rw [coeff_mul _ _ ⟨h1, T.good_left p.1 p.2 (h3.symm ▸ hg)⟩, Finset.mul_sum, Finset.sum_mul]
  have hR : (f * (g * h)).coeff s = ∑ x ∈ (T.anti s).sigma (fun p => T.anti p.2),
      T.sgn x.1.1 x.1.2 * f.coeff x.1.1 * (T.sgn x.2.1 x.2.2 * g.coeff x.2.1 *
        h.coeff x.2.2) := by
    rw [coeff_mul _ _ ⟨hK, hg⟩, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    rw [coeff_mul _ _ ⟨h2, good_right (h3.symm ▸ hg)⟩, Finset.mul_sum]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨-, hb, hs⟩ := (T.mem_anti _ _).mp hx1
    obtain ⟨hc, hd, ha⟩ := (T.mem_anti _ _).mp hx2
    dsimp only at *
    refine Finset.mem_sigma.mpr ⟨(T.mem_anti _ _).mpr ⟨hc, T.K.add_mem hd hb, ?_⟩,
      (T.mem_anti _ _).mpr ⟨hd, hb, rfl⟩⟩
    dsimp only
    rw [← add_assoc, ha, hs]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ha, -, hs⟩ := (T.mem_anti _ _).mp hx1
    obtain ⟨hc, hd, hb⟩ := (T.mem_anti _ _).mp hx2
    dsimp only at *
    refine Finset.mem_sigma.mpr ⟨(T.mem_anti _ _).mpr ⟨T.K.add_mem ha hc, hd, ?_⟩,
      (T.mem_anti _ _).mpr ⟨ha, hc, rfl⟩⟩
    dsimp only
    rw [add_assoc, hb, hs]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨-, -, ha⟩ := (T.mem_anti _ _).mp (Finset.mem_sigma.mp hx).2
    dsimp only at *
    subst ha
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨-, -, hb⟩ := (T.mem_anti _ _).mp (Finset.mem_sigma.mp hx).2
    dsimp only at *
    subst hb
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨-, -, ha⟩ := (T.mem_anti _ _).mp (Finset.mem_sigma.mp hx).2
    dsimp only at *
    subst ha
    rw [T.sgn_add_left, T.sgn_add_right]
    ring

protected theorem one_mul' (f : TwistSeries T) : 1 * f = f := by
  refine ext_of_mem fun s hK hg => ?_
  rw [coeff_mul _ _ ⟨hK, hg⟩, Finset.sum_eq_single (0, s)]
  · rw [coeff_one, if_pos rfl, T.sgn_zero_left, one_mul, one_mul]
  · rintro ⟨a, b⟩ hp hne
    obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl ((zero_add b).symm.trans h3))
    rw [coeff_one, if_neg ha, mul_zero, zero_mul]
  · intro h
    exact absurd ((T.mem_anti _ _).mpr ⟨T.K.zero_mem, hK, zero_add s⟩) h

protected theorem mul_one' (f : TwistSeries T) : f * 1 = f := by
  refine ext_of_mem fun s hK hg => ?_
  rw [coeff_mul _ _ ⟨hK, hg⟩, Finset.sum_eq_single (s, 0)]
  · rw [coeff_one, if_pos rfl, T.sgn_zero_right, one_mul, mul_one]
  · rintro ⟨a, b⟩ hp hne
    obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext ((add_zero a).symm.trans h3) rfl)
    rw [coeff_one, if_neg hb, mul_zero]
  · intro h
    exact absurd ((T.mem_anti _ _).mpr ⟨hK, T.K.zero_mem, add_zero s⟩) h

instance : Ring (TwistSeries T) where
  mul_assoc := TwistSeries.mul_assoc'
  one_mul := TwistSeries.one_mul'
  mul_one := TwistSeries.mul_one'
  left_distrib f g h := ext_of_mem fun s hK hg => by
    rw [coeff_add, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [coeff_add, mul_add]
  right_distrib f g h := ext_of_mem fun s hK hg => by
    rw [coeff_add, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [coeff_add, mul_add, add_mul]
  zero_mul f := ext_of_mem fun s hK hg => by
    rw [coeff_mul _ _ ⟨hK, hg⟩, coeff_zero]
    exact Finset.sum_eq_zero fun p _ => by rw [coeff_zero, mul_zero, zero_mul]
  mul_zero f := ext_of_mem fun s hK hg => by
    rw [coeff_mul _ _ ⟨hK, hg⟩, coeff_zero]
    exact Finset.sum_eq_zero fun p _ => by rw [coeff_zero, mul_zero]
  neg_add_cancel := neg_add_cancel
  zsmul := zsmulRec

instance : Algebra ℂ (TwistSeries T) :=
  Algebra.ofModule
    (fun c f g => ext_of_mem fun s hK hg => by
      rw [coeff_smul, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [coeff_smul]; ring)
    (fun c f g => ext_of_mem fun s hK hg => by
      rw [coeff_smul, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [coeff_smul]; ring)

/-- The coefficient at an element, as a linear functional. -/
def coeffHom (T : TwistData G) (s : G) : TwistSeries T →ₗ[ℂ] ℂ where
  toFun f := f.coeff s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeffHom_apply (s : G) (f : TwistSeries T) : coeffHom T s f = f.coeff s := (rfl)

/-- Two series commute up to a scalar if the sign does so on all pairs of elements of their
supports with admissible sum. -/
theorem mul_eq_smul_mul (f g : TwistSeries T) (c : ℂ)
    (h : ∀ p q, f.coeff p ≠ 0 → g.coeff q ≠ 0 → T.good (p + q) → T.sgn p q = c * T.sgn q p) :
    f * g = c • (g * f) := by
  refine ext_of_mem fun s hK hg => ?_
  rw [coeff_smul, coeff_mul _ _ ⟨hK, hg⟩, coeff_mul _ _ ⟨hK, hg⟩, Finset.mul_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    exact (T.mem_anti _ _).mpr ⟨h2, h1, (add_comm b a).trans h3⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    exact (T.mem_anti _ _).mpr ⟨h2, h1, (add_comm b a).trans h3⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
    dsimp only [Prod.swap] at *
    by_cases ha : f.coeff a = 0
    · rw [ha]; ring
    by_cases hb : g.coeff b = 0
    · rw [hb]; ring
    rw [h a b ha hb (h3.symm ▸ hg)]
    ring

end TwistSeries

end HodgeAtoms
