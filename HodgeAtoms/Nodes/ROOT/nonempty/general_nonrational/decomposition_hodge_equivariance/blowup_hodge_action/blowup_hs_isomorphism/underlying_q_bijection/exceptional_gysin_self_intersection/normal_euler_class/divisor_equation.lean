module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.RingEquiv
import Hironaka.Scheme.IdealSheaf.Order.Basic
import Other.AlgebraicGeometry.Smooth.RegularLocal

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- **The local equation of a smooth divisor has order one.** Let `D` be a smooth effective Cartier
divisor in a smooth complex scheme, with equation `g` on an affine open `U`. At every point of `D`
in `U` the germ of `g` is not in the square of the maximal ideal. -/
theorem divisorEquation_germ_notMem_maximalIdeal_sq {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (d e : ℕ) [SmoothOfRelativeDimension d f]
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension e (I.subschemeι ≫ f)]
    (U : Y.affineOpens) (g : Γ(Y, U)) (hIg : I.ideal U = Ideal.span {g})
    (y : Y) (hyU : y ∈ U.1) (hy : y ∈ I.support) :
    Y.presheaf.germ U.1 y hyU g ∉ (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ^ 2 := by
  have hrange : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hy
  obtain ⟨z, rfl⟩ := hrange
  have hspan : I.stalkIdeal (I.subschemeι z) =
      Ideal.span {Y.presheaf.germ U.1 (I.subschemeι z) hyU g} := by
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map I U (I.subschemeι z) hyU, hIg, Ideal.map_span,
      Set.image_singleton]
  have : IsRegularLocalRing (Y.presheaf.stalk (I.subschemeι z)) :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := d) (f := f) _
  have : IsRegularLocalRing (I.subscheme.presheaf.stalk z) :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := e)
      (f := I.subschemeι ≫ f) _
  have : IsRegularLocalRing
      (Y.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z)) :=
    (RingEquiv.isRegularLocalRing_iff (I.stalkQuotientStalkIdealEquiv z)).mpr inferInstance
  have hne : I.stalkIdeal (I.subschemeι z) ≠ ⊥ := by
    obtain ⟨a, ha, haI⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
    rw [haI]
    intro h
    have h0 : a = 0 := Ideal.span_singleton_eq_bot.mp h
    exact one_ne_zero (ha (a₁ := (1 : Y.presheaf.stalk (I.subschemeι z))) (a₂ := 0)
      (by rw [h0]; simp))
  obtain ⟨ρ, hρ, hρ2⟩ := Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient _ hne
  intro hmem
  rw [hspan] at hρ
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hρ
  exact hρ2 (Ideal.mul_mem_right _ _ hmem)

/-- A local equation of a divisor, times a unit, is a non-unit at a point exactly when the point
lies on the divisor. -/
theorem isUnit_germ_divisorEquation_iff {Y : Scheme.{0}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (g : Γ(Y, U)) (hIg : I.ideal U = Ideal.span {g})
    (y : Y) (hyU : y ∈ U.1) :
    ¬ IsUnit (Y.presheaf.germ U.1 y hyU g) ↔ y ∈ I.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_stalkIdeal_le_maximalIdeal,
    Scheme.IdealSheafData.stalkIdeal_eq_map I U y hyU, hIg, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

end HodgeAtoms
