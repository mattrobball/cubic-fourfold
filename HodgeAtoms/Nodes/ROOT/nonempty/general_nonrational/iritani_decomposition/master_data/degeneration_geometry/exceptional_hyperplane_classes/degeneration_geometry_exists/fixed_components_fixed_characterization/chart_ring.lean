module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

public section

open AlgebraicGeometry

namespace HodgeAtoms

variable {R : Type*} [CommRing R] {J : Ideal R} {g : R}

/-- The generator of a blowup chart is a nonzerodivisor in the chart ring:
it maps to a unit in the localization away from it, and the chart ring
embeds in that localization. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_gen_nzd"]
theorem affineBlowUpGenMemNonZeroDivisors (J : Ideal R) (g : R) :
    algebraMap R (affineBlowUpAlgebra J g) g ∈
      nonZeroDivisors (affineBlowUpAlgebra J g) := by
  rw [mem_nonZeroDivisors_iff]
  have key : ∀ x : affineBlowUpAlgebra J g,
      algebraMap R (affineBlowUpAlgebra J g) g * x = 0 → x = 0 := by
    intro x hx
    apply Subtype.ext
    have hx2 : algebraMap R (Localization.Away g) g *
        (x : Localization.Away g) = 0 := by
      have h := congrArg (affineBlowUpAlgebra J g).val hx
      simpa using h
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) (x := g)
    have : (x : Localization.Away g) = 0 :=
      hu.mul_right_eq_zero.mp hx2
    simp [this]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

/-- In a blowup chart ring, the generator times the fraction `x / g` is `x`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_gen_mul_frac"]
theorem affineBlowUpGenMulFrac {x : R} (hx : x ∈ J) :
    algebraMap R (affineBlowUpAlgebra J g) g *
        affineBlowUpAlgebra.frac (I := J) (a := g) hx =
      algebraMap R (affineBlowUpAlgebra J g) x := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    affineBlowUpAlgebra.coe_frac]
  calc algebraMap R (Localization.Away g) g *
        (algebraMap R (Localization.Away g) x * IsLocalization.Away.invSelf g)
      = algebraMap R (Localization.Away g) x *
        (algebraMap R (Localization.Away g) g * IsLocalization.Away.invSelf g) := by
        ring
    _ = algebraMap R (Localization.Away g) x := by
        rw [IsLocalization.Away.mul_invSelf, mul_one]

/-- Cancellation by the chart generator. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_eq_of_gen_mul"]
theorem affineBlowUpEqOfGenMulEq {z w : affineBlowUpAlgebra J g}
    (h : algebraMap R (affineBlowUpAlgebra J g) g * z =
      algebraMap R (affineBlowUpAlgebra J g) g * w) : z = w := by
  have h0 := (mem_nonZeroDivisors_iff.mp
    (affineBlowUpGenMemNonZeroDivisors J g)).1 (w - z) (by rw [mul_sub, h, sub_self])
  exact (sub_eq_zero.mp h0).symm

/-- The fraction of the generator by itself is `1`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_self"]
theorem affineBlowUpFracSelf (hg : g ∈ J) :
    affineBlowUpAlgebra.frac (I := J) (a := g) hg = 1 :=
  affineBlowUpEqOfGenMulEq (by rw [affineBlowUpGenMulFrac hg, mul_one])

/-- The fraction of `0` is `0`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_zero"]
theorem affineBlowUpFracZero (h0 : (0 : R) ∈ J) :
    affineBlowUpAlgebra.frac (I := J) (a := g) h0 = 0 := by
  apply Subtype.ext
  simp

/-- Fractions add. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_add"]
theorem affineBlowUpFracAdd {x y : R} (hx : x ∈ J) (hy : y ∈ J) :
    affineBlowUpAlgebra.frac (I := J) (a := g) hx +
        affineBlowUpAlgebra.frac (I := J) (a := g) hy =
      affineBlowUpAlgebra.frac (I := J) (a := g) (add_mem hx hy) := by
  apply Subtype.ext
  simp [map_add, add_mul]

/-- Fractions commute with multiplication by ring elements. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_algebraMap_mul"]
theorem affineBlowUpFracAlgebraMapMul (r : R) {x : R} (hx : x ∈ J) :
    algebraMap R (affineBlowUpAlgebra J g) r *
        affineBlowUpAlgebra.frac (I := J) (a := g) hx =
      affineBlowUpAlgebra.frac (I := J) (a := g) (J.smul_mem r hx) := by
  apply Subtype.ext
  simp [map_mul, mul_assoc]

/-- The lift of a ring map `β` to a chart ring satisfies
`β(g) · lift(x / g) = β(x)`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_lift_frac_mul"]
theorem affineBlowUpLiftFracMul {S : Type*} [CommRing S] (β : R →+* S)
    (hg : g ∈ J) (hβg : β g ∈ nonZeroDivisors S)
    (hβJ : J.map β = Ideal.span {β g}) {x : R} (hx : x ∈ J) :
    β g * affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx) = β x := by
  have h := congrArg (affineBlowUpAlgebra.lift β hg hβg hβJ)
    (affineBlowUpGenMulFrac (J := J) (g := g) hx)
  have hcomp := affineBlowUpAlgebra.lift_comp_algebraMap β hg hβg hβJ
  rw [map_mul] at h
  have e1 : affineBlowUpAlgebra.lift β hg hβg hβJ
      (algebraMap R (affineBlowUpAlgebra J g) g) = β g := by
    rw [← RingHom.comp_apply, hcomp]
  have e2 : affineBlowUpAlgebra.lift β hg hβg hβJ
      (algebraMap R (affineBlowUpAlgebra J g) x) = β x := by
    rw [← RingHom.comp_apply, hcomp]
  rw [e1, e2] at h
  exact h

/-- If `β` negates the generator and fixes `x`, its lift negates `x / g`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_lift_neg"]
theorem affineBlowUpFracLiftNeg (β : R →+* affineBlowUpAlgebra J g)
    (hg : g ∈ J) (hβg : β g ∈ nonZeroDivisors (affineBlowUpAlgebra J g))
    (hβJ : J.map β = Ideal.span {β g})
    (hβgneg : β g = -algebraMap R (affineBlowUpAlgebra J g) g)
    {x : R} (hx : x ∈ J) (hβx : β x = algebraMap R (affineBlowUpAlgebra J g) x) :
    affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
      -affineBlowUpAlgebra.frac (I := J) (a := g) hx := by
  have hmul := affineBlowUpLiftFracMul β hg hβg hβJ hx
  rw [hβgneg, hβx] at hmul
  have h2 : algebraMap R (affineBlowUpAlgebra J g) g *
        (-((affineBlowUpAlgebra.lift β hg hβg hβJ)
          (affineBlowUpAlgebra.frac (I := J) (a := g) hx))) =
      algebraMap R (affineBlowUpAlgebra J g) g *
        affineBlowUpAlgebra.frac (I := J) (a := g) hx := by
    linear_combination hmul - affineBlowUpGenMulFrac (J := J) (g := g) hx
  have h3 := affineBlowUpEqOfGenMulEq h2
  calc affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx)
      = -(-((affineBlowUpAlgebra.lift β hg hβg hβJ)
          (affineBlowUpAlgebra.frac (I := J) (a := g) hx))) := (neg_neg _).symm
    _ = -affineBlowUpAlgebra.frac (I := J) (a := g) hx := congrArg Neg.neg h3

/-- If `β` fixes the generator and `x`, its lift fixes `x / g`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_lift_pos"]
theorem affineBlowUpFracLiftPos (β : R →+* affineBlowUpAlgebra J g)
    (hg : g ∈ J) (hβg : β g ∈ nonZeroDivisors (affineBlowUpAlgebra J g))
    (hβJ : J.map β = Ideal.span {β g})
    (hβgpos : β g = algebraMap R (affineBlowUpAlgebra J g) g)
    {x : R} (hx : x ∈ J) (hβx : β x = algebraMap R (affineBlowUpAlgebra J g) x) :
    affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
      affineBlowUpAlgebra.frac (I := J) (a := g) hx := by
  apply affineBlowUpEqOfGenMulEq
  rw [affineBlowUpGenMulFrac hx, ← hβgpos, ← hβx]
  exact affineBlowUpLiftFracMul β hg hβg hβJ hx

/-- If `β` fixes the generator and negates `x`, its lift negates `x / g`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_frac_lift_neg_of_pos"]
theorem affineBlowUpFracLiftNegOfPos (β : R →+* affineBlowUpAlgebra J g)
    (hg : g ∈ J) (hβg : β g ∈ nonZeroDivisors (affineBlowUpAlgebra J g))
    (hβJ : J.map β = Ideal.span {β g})
    (hβgpos : β g = algebraMap R (affineBlowUpAlgebra J g) g)
    {x : R} (hx : x ∈ J)
    (hβx : β x = -algebraMap R (affineBlowUpAlgebra J g) x) :
    affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
      -affineBlowUpAlgebra.frac (I := J) (a := g) hx := by
  apply affineBlowUpEqOfGenMulEq
  calc algebraMap R (affineBlowUpAlgebra J g) g *
        affineBlowUpAlgebra.lift β hg hβg hβJ
          (affineBlowUpAlgebra.frac (I := J) (a := g) hx)
      = β g * affineBlowUpAlgebra.lift β hg hβg hβJ
          (affineBlowUpAlgebra.frac (I := J) (a := g) hx) :=
        congrArg (· * _) hβgpos.symm
    _ = β x := affineBlowUpLiftFracMul β hg hβg hβJ hx
    _ = -algebraMap R (affineBlowUpAlgebra J g) x := hβx
    _ = algebraMap R (affineBlowUpAlgebra J g) g *
          (-affineBlowUpAlgebra.frac (I := J) (a := g) hx) := by
        linear_combination affineBlowUpGenMulFrac (J := J) (g := g) hx

/-- If `β x = 0`, the lift of `x / g` is `0`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_lift_frac_eq_zero"]
theorem affineBlowUpLiftFracEqZero {S : Type*} [CommRing S] (β : R →+* S)
    (hg : g ∈ J) (hβg : β g ∈ nonZeroDivisors S)
    (hβJ : J.map β = Ideal.span {β g})
    {x : R} (hx : x ∈ J) (hβx : β x = 0) :
    affineBlowUpAlgebra.lift β hg hβg hβJ
        (affineBlowUpAlgebra.frac (I := J) (a := g) hx) = 0 := by
  have hmul := affineBlowUpLiftFracMul β hg hβg hβJ hx
  rw [hβx] at hmul
  exact (mem_nonZeroDivisors_iff.mp hβg).1 _ hmul

/-- In a `ℂ`-algebra, `x = -x` implies `x = 0`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_eq_zero_of_neg_eq"]
theorem eqZeroOfNegEqSelf {S : Type*} [CommRing S] [Algebra ℂ S] {x : S}
    (h : -x = x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    calc x + x = x + (-x) := by rw [h]
      _ = 0 := add_neg_cancel x
  rw [Algebra.smul_def] at h2
  calc x = algebraMap ℂ S (2⁻¹ : ℂ) * (algebraMap ℂ S (2 : ℂ) * x) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- Two algebra maps out of a chart ring agreeing on the fractions of a
generating set of the ideal are equal. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.chart_ring_algHom_ext_span"]
theorem affineBlowUpAlgHomExtOfSpan {S : Type*} [CommRing S] [Algebra R S]
    {φ ψ : affineBlowUpAlgebra J g →ₐ[R] S} {G : Set R}
    (hJ : J = Ideal.span G)
    (hG : ∀ x ∈ G, ∀ hx : x ∈ J,
      φ (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
        ψ (affineBlowUpAlgebra.frac (I := J) (a := g) hx)) : φ = ψ := by
  apply affineBlowUpAlgebra.algHom_ext
  intro x hx
  have hexp : ∀ y : R, y ∈ Submodule.span R G → y ∈ J := by
    intro y hy
    rw [hJ]
    exact hy
  have hx' : x ∈ Submodule.span R G := by
    rw [hJ] at hx
    exact hx
  refine Submodule.span_induction (p := fun y hy =>
    φ (affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy)) =
      ψ (affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy))) ?_ ?_ ?_ ?_ hx'
  · intro y hy
    exact hG y hy _
  · have hz : ∀ h : (0 : R) ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h = 0 :=
      fun h => affineBlowUpFracZero h
    rw [hz, map_zero, map_zero]
  · intro x y hx hy ihx ihy
    have e : ∀ h : x + y ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h =
          affineBlowUpAlgebra.frac (I := J) (a := g) (hexp x hx) +
            affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy) :=
      fun h => (affineBlowUpFracAdd (hexp x hx) (hexp y hy)).symm
    rw [e, map_add, map_add, ihx, ihy]
  · intro r x hx ih
    have e : ∀ h : r • x ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h =
          algebraMap R (affineBlowUpAlgebra J g) r *
            affineBlowUpAlgebra.frac (I := J) (a := g) (hexp x hx) :=
      fun h => (affineBlowUpFracAlgebraMapMul r (hexp x hx)).symm
    rw [e, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, ih]

end HodgeAtoms
