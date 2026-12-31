module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees.api


public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra
namespace HodgeAtoms.Stack
open LaurentPolynomial

/-- An extended Rees homomorphism preserving constants and the parameter carries the nested centre to the nested centre after extension of both ideals. -/
theorem coneSpecialization_nestedMap {R S : CommRingCat.{0}} (f : R ⟶ S)
    (I J : Ideal R) (I' J' : Ideal S) (e : I.map f.hom = I') (e' : J.map f.hom = J')
    (k : CommRingCat.of I.extendedReesAlgebra ⟶ CommRingCat.of I'.extendedReesAlgebra)
    (ht : k (tInv I) = tInv I')
    (hc : ∀ r : R, k (algebraMap R I.extendedReesAlgebra r) =
        algebraMap S I'.extendedReesAlgebra (f r)) :
    (nestedIdeal I J).map k.hom = nestedIdeal I' J' := by
  have one {A : Type} [CommRing A] (P : Ideal A) (a : A) (ha : a ∈ P) :
      C a * T 1 ∈ P.extendedReesAlgebra :=
    Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)
  have mul {A : Type} [CommRing A] (P : Ideal A) (a : A) (x : P.extendedReesAlgebra)
      (hx : (x : LaurentPolynomial A) = C a * T 1) :
      tInv P * x = algebraMap A P.extendedReesAlgebra a := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, coe_tInv, hx, Subalgebra.coe_algebraMap, ← C_eq_algebraMap,
      T_mul, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  have gen (a : R) (ha : a ∈ I) (x : I.extendedReesAlgebra)
      (hx : (x : LaurentPolynomial R) = C a * T 1) :
      ((k x : I'.extendedReesAlgebra) : LaurentPolynomial S) = C (f a) * T 1 := by
    let y : I'.extendedReesAlgebra := ⟨C (f a) * T 1, one I' _ (e ▸ Ideal.mem_map_of_mem f.hom ha)⟩
    have eq : tInv I' * (k x : I'.extendedReesAlgebra) = tInv I' * y := by
      rw [mul I' (f a) y rfl, ← hc, ← mul I a x hx, map_mul, ht]
    have hh := congrArg Subtype.val eq
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_tInv] at hh
    exact (isUnit_T (-1 : ℤ)).mul_right_inj.mp hh
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, nestedIdeal_eq_span, Ideal.span_le]
    rintro x (⟨b, hb, rfl⟩ | ⟨a, ha, hx⟩)
    · change k (algebraMap R I.extendedReesAlgebra b) ∈ nestedIdeal I' J'
      rw [hc, nestedIdeal_eq_span]
      exact Ideal.subset_span (Or.inl ⟨f b, e' ▸ Ideal.mem_map_of_mem f.hom hb, rfl⟩)
    · change k x ∈ nestedIdeal I' J'
      rw [nestedIdeal_eq_span]
      exact Ideal.subset_span (Or.inr ⟨f a, e ▸ Ideal.mem_map_of_mem f.hom ha, gen a ha x hx⟩)
  let Q := (nestedIdeal I J).map k.hom
  have constants : J' ≤ Q.comap (algebraMap S I'.extendedReesAlgebra) := by
    rw [← e', Ideal.map_le_iff_le_comap]
    intro b hb
    change algebraMap S I'.extendedReesAlgebra (f b) ∈ Q
    rw [← hc]
    apply Ideal.mem_map_of_mem
    rw [nestedIdeal_eq_span]
    exact Ideal.subset_span (Or.inl ⟨b, hb, rfl⟩)
  rw [nestedIdeal_eq_span, Ideal.span_le]
  rintro x (⟨b, hb, rfl⟩ | ⟨a, ha, hx⟩)
  · exact constants hb
  have hh : ∃ y ∈ Q, (y : LaurentPolynomial S) = C a * T 1 := by
    rw [← e, Ideal.map] at ha
    refine Submodule.span_induction (p := fun a _ => ∃ y ∈ Q,
      (y : LaurentPolynomial S) = C a * T 1) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨b, hb, rfl⟩
      let y : I.extendedReesAlgebra := ⟨_, one I b hb⟩
      refine ⟨k y, Ideal.mem_map_of_mem k.hom ?_, gen b hb y rfl⟩
      rw [nestedIdeal_eq_span]
      exact Ideal.subset_span (Or.inr ⟨b, hb, rfl⟩)
    · exact ⟨0, Q.zero_mem, by simp⟩
    · rintro a b _ _ ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
      exact ⟨y + z, Q.add_mem hy hz, by rw [Subalgebra.coe_add, ey, ez, map_add, add_mul]⟩
    · rintro r a _ ⟨y, hy, ey⟩
      refine ⟨algebraMap S _ r * y, Q.mul_mem_left _ hy, ?_⟩
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, ← C_eq_algebraMap, ey,
        smul_eq_mul, map_mul, mul_assoc]
  obtain ⟨y, hy, ey⟩ := hh
  exact (show y = x from Subtype.ext (ey.trans hx.symm)) ▸ hy


end HodgeAtoms.Stack
