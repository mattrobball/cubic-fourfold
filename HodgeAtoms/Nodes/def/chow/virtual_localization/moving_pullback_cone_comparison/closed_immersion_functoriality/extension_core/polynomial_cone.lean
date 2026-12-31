module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_span

public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A choice of ideal generators presents the special fibre of the extended Rees algebra as a quotient of the polynomial ring on the normal coordinates. -/
theorem coneSpecialization_polynomialCone {R G σ : Type} [CommRing R] [CommRing G]
    (I : Ideal R) (α : σ → R) (ha : I = Ideal.span (Set.range α))
    (π : I.extendedReesAlgebra →+* G) (sur : Function.Surjective π)
    (ker : RingHom.ker π = Ideal.span {tInv I}) :
    ∃ f : MvPolynomial σ (R ⧸ I) →+* G, Function.Surjective f ∧
      (∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a)) ∧
      ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z := by
  let ι := algebraMap R I.extendedReesAlgebra
  have p : π (tInv I) = 0 := by
    rw [← RingHom.mem_ker, ker]
    exact Ideal.mem_span_singleton_self _
  have div (a : R) (h : a ∈ I) : ∃ x, tInv I * x = ι a := by
    refine ⟨⟨C a * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using h)⟩, ?_⟩
    apply Subtype.ext
    unfold ι
    rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
    change T (-1) * (C a * T 1) = C a
    rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
  have h (i : σ) : α i ∈ I := by rw [ha]; exact Ideal.subset_span (Set.mem_range_self i)
  choose x hx using fun i => div _ (h i)
  have hk : I ≤ RingHom.ker (π.comp ι) := by
    intro a ha
    obtain ⟨z, hz⟩ := div a ha
    change π (ι a) = 0
    rw [← hz, map_mul, p, zero_mul]
  let f := MvPolynomial.eval₂Hom (Ideal.Quotient.lift I (π.comp ι) hk) (π ∘ x)
  have fc (a : R) : f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (ι a) := by
    unfold f
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  have fx (i : σ) : f (MvPolynomial.X i) = π (x i) := MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨f, ?_, fc, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := sur y
    refine coneSpecialization_reesSpan I _ ha (f.range.comap π) (fun a => ⟨_, fc a⟩)
      ⟨0, (map_zero f).trans p.symm⟩ ?_ z
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, ⟨_, fx i⟩, hx i⟩
  · intro i z hz
    rw [fx]
    apply congrArg π
    apply Subtype.ext
    have eq := congrArg Subtype.val ((hx i).trans hz.symm)
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_tInv] at eq
    exact (isUnit_T (-1 : ℤ)).mul_right_inj.mp eq

end HodgeAtoms.Stack
