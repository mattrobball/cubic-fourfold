module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees.api

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- In the nested Rees ring, elements of J divide by the outer parameter and elements of I divide by the product of both parameters. -/
theorem coneSpecialization_dividedCoordinates {R : Type} [CommRing R] (I J : Ideal R) :
    let B := (nestedIdeal I J).extendedReesAlgebra
    let u := tInv (nestedIdeal I J)
    let v := algebraMap I.extendedReesAlgebra B (tInv I)
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    (∀ a ∈ I, ∃ x, v * (u * x) = ι a) ∧ (∀ b ∈ J, ∃ y, u * y = ι b) := by
  intro B u v ι
  have div {S : Type} [CommRing S] (K : Ideal S) (a : S) (ha : a ∈ K) :
      ∃ x : K.extendedReesAlgebra, tInv K * x = algebraMap S _ a ∧
        (x : LaurentPolynomial S) = C a * T 1 := by
    refine ⟨⟨C a * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)⟩,
      ?_, rfl⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
    change T (-1) * (C a * T 1) = C a
    rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
  constructor
  · intro a ha
    obtain ⟨z, hz, hcz⟩ := div I a ha
    have hm : z ∈ nestedIdeal I J := by
      rw [nestedIdeal_eq_span]
      exact Ideal.subset_span (Or.inr ⟨a, ha, hcz⟩)
    obtain ⟨x, hx, -⟩ := div (nestedIdeal I J) z hm
    refine ⟨x, ?_⟩
    change u * x = _ at hx
    rw [hx]
    exact (map_mul (algebraMap I.extendedReesAlgebra B) _ _).symm.trans
      (congrArg (algebraMap I.extendedReesAlgebra B) hz)
  · intro b hb
    have hm : algebraMap R I.extendedReesAlgebra b ∈ nestedIdeal I J := by
      rw [nestedIdeal_eq_span]
      exact Ideal.subset_span (Or.inl ⟨b, hb, rfl⟩)
    obtain ⟨y, hy, -⟩ := div (nestedIdeal I J) _ hm
    exact ⟨y, hy⟩

end HodgeAtoms.Stack
