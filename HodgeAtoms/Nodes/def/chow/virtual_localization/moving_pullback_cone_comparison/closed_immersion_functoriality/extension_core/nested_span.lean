module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.division_span
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_span
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees.api

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A subring of the nested Rees algebra containing both parameters, constants and the divided coordinates of generators of I and J modulo I is the whole ring. -/
theorem coneSpecialization_nestedSpan {R σ τ : Type} [CommRing R]
    (I J : Ideal R) (α : σ → R) (β : τ → R)
    (ha : I = Ideal.span (Set.range α)) (hb : J = I ⊔ Ideal.span (Set.range β)) :
    let B := (nestedIdeal I J).extendedReesAlgebra
    let u := tInv (nestedIdeal I J)
    let v := algebraMap I.extendedReesAlgebra B (tInv I)
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    ∀ (U : Subring B), (∀ a, ι a ∈ U) → u ∈ U → v ∈ U →
      (∀ i, ∃ y ∈ U, v * (u * y) = ι (α i)) →
      (∀ j, ∃ y ∈ U, u * y = ι (β j)) → ∀ x, x ∈ U := by
  intro B u v ι U hc hu hv hi hj
  let k := algebraMap I.extendedReesAlgebra B
  have ai : ∀ a ∈ I, ∃ y ∈ U, (v * u) * y = ι a := by
    intro a ha₁
    rw [ha] at ha₁
    refine coneSpecialization_divisionSpan ι U hc _ _ ?_ a ha₁
    rintro _ ⟨i, rfl⟩
    simpa only [mul_assoc] using hi i
  have aj : ∀ b ∈ J, ∃ y ∈ U, u * y = ι b := by
    intro a ha₁
    rw [hb, ha, ← Ideal.span_union] at ha₁
    refine coneSpecialization_divisionSpan ι U hc _ _ ?_ a ha₁
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨y, hy, ey⟩ := hi i
      exact ⟨v * y, U.mul_mem hv hy, (mul_left_comm u v y).trans ey⟩
    · exact hj j
  have reg : ∀ x y : B, v * x = v * y → x = y := by
    intro x y e
    have hh := congrArg Subtype.val e
    change ((algebraMap I.extendedReesAlgebra B (tInv I) * x : B) :
      LaurentPolynomial I.extendedReesAlgebra) = _ at hh
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      ← C_eq_algebraMap] at hh
    have inj : Function.Injective (fun x : I.extendedReesAlgebra => tInv I * x) := by
      intro a b h
      have hx := congrArg Subtype.val h
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_tInv] at hx
      exact Subtype.ext ((isUnit_T (-1 : ℤ)).mul_right_inj.mp hx)
    apply Subtype.ext
    ext n : 1
    apply inj
    simpa [v, Subalgebra.coe_algebraMap, ← C_eq_algebraMap] using congrArg (fun z : LaurentPolynomial I.extendedReesAlgebra => z.coeff n) hh
  have inner (a : R) (ha : a ∈ I) (x : I.extendedReesAlgebra)
      (ex : tInv I * x = algebraMap R _ a) : ∃ y ∈ U, u * y = k x := by
    obtain ⟨y, hy, ey⟩ := ai a ha
    refine ⟨y, hy, reg _ _ ?_⟩
    rw [← mul_assoc, ey]
    exact (congrArg k ex).symm.trans (map_mul k _ _)
  have hk : ∀ x, k x ∈ U := by
    refine coneSpecialization_reesSpan I _ ha (U.comap k) hc hv ?_
    rintro _ ⟨i, rfl⟩
    have h : α i ∈ I := ha.symm ▸ Ideal.subset_span (Set.mem_range_self i)
    let x : I.extendedReesAlgebra :=
      ⟨C (α i) * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using h)⟩
    have he : tInv I * x = algebraMap R _ (α i) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
      change T (-1) * (C (α i) * T 1) = C (α i)
      rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
    obtain ⟨y, hy, ey⟩ := inner _ h x he
    exact ⟨x, show k x ∈ U by rw [← ey]; exact U.mul_mem hu hy, he⟩
  refine coneSpecialization_reesSpan _ _ (nestedIdeal_eq_span I J) U hk hu ?_
  rintro x (⟨b, hb, rfl⟩ | ⟨a, ha, hx⟩)
  · exact aj b hb
  · apply inner a ha
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_tInv, hx, Subalgebra.coe_algebraMap, ← C_eq_algebraMap,
      mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]

end HodgeAtoms.Stack
