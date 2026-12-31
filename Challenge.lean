import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A nonrational complex cubic fourfold

This file states two theorems using Mathlib only. It imports nothing from this project.

* `exists_not_rational`: some smooth cubic hypersurface in `ℙ⁵` over `ℂ` is not rational.
* `very_general_not_rational`: a very general one is not. A cubic form `F` in six variables has one
  coefficient for each monomial of degree 3. There are countably many nonzero polynomials `G i` in those
  coefficients such that, if none of them vanishes at the coefficients of `F` and the cubic `F = 0` is
  smooth, then that cubic is not rational.

"Not rational" is stated as: not birational over `ℂ` to affine 4-space. Mathlib's `Scheme.IsRationalOver`
allows affine space of any dimension. A smooth cubic in `ℙ⁵` has dimension 4 and birational varieties have
equal dimension, so 4 is the only dimension to exclude.
-/

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace CubicFourfold

/-- Polynomials in six variables over `ℂ`. -/
abbrev Poly := MvPolynomial (Fin 6) ℂ

/-- The forms of degree `n`. -/
noncomputable abbrev forms (n : ℕ) : Submodule ℂ Poly := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree `n` part of `ℂ[x₀, …, x₅] / (F)`: the classes of the forms of degree `n`. -/
noncomputable def piece (F : Poly) (n : ℕ) : Submodule ℂ (Poly ⧸ Ideal.span {F}) :=
  (forms n).map (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap

theorem piece_isInternal {F : Poly} (hF : F.IsHomogeneous 3) : DirectSum.IsInternal (piece F) := by
  have hI : (Ideal.span {F}).IsHomogeneous forms :=
    Ideal.homogeneous_span forms {F} (by rintro _ rfl; exact ⟨3, hF⟩)
  let p (i : ℕ) : (Poly ⧸ Ideal.span {F}) →+ (Poly ⧸ Ideal.span {F}) :=
    QuotientAddGroup.map (Ideal.span {F}).toAddSubgroup (Ideal.span {F}).toAddSubgroup
      (GradedRing.proj forms i) (fun x hx => hI.mem_iff.mp hx i)
  have hp (i j : ℕ) (x : piece F j) : p i x = if i = j then (x : Poly ⧸ Ideal.span {F}) else 0 := by
    obtain ⟨a, ha, hqa⟩ := Submodule.mem_map.1 x.property
    rw [← hqa]
    change Ideal.Quotient.mk _ (GradedRing.proj forms i a) = _
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem forms ha]
    split_ifs with hij
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hij]
  have hleft (x : ⨁ i, piece F i) (i : ℕ) :
      p i (DirectSum.coeAddMonoidHom (piece F) x) = (x i : Poly ⧸ Ideal.span {F}) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [DirectSum.coeAddMonoidHom_of, hp]
      split_ifs with hij
      · subst j
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hij]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  constructor
  · intro x y hxy
    ext i
    rw [← hleft x i, ← hleft y i, hxy]
  · have h : ⨆ i, piece F i = ⊤ := by
      simp only [piece]
      rw [← Submodule.map_iSup,
        (DirectSum.Decomposition.isInternal forms).submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top]
      exact Ideal.Quotient.mk_surjective
    exact LinearMap.range_eq_top.mp (DirectSum.range_coeLinearMap.trans h)

/-- `ℂ[x₀, …, x₅] / (F)` is graded by degree when `F` is a cubic form. -/
@[reducible] noncomputable def grading {F : Poly} (hF : F.IsHomogeneous 3) :
    GradedAlgebra (piece F) :=
  letI : SetLike.GradedMonoid (piece F) :=
    { one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))⟩
      mul_mem := by
        rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})) a b⟩ }
  { (piece_isInternal hF).chooseDecomposition with }

/-- The cubic hypersurface `F = 0` in `ℙ⁵`, namely `Proj (ℂ[x₀, …, x₅] / (F))`. -/
noncomputable def hypersurface {F : Poly} (hF : F.IsHomogeneous 3) : Scheme :=
  letI := grading hF
  Proj (piece F)

/-- The map from the cubic hypersurface to `Spec ℂ`. -/
noncomputable def toSpec {F : Poly} (hF : F.IsHomogeneous 3) :
    hypersurface hF ⟶ Spec (CommRingCat.of ℂ) :=
  letI := grading hF
  Proj.toSpecZero (piece F) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (piece F 0)))

/-- **There is a smooth complex cubic fourfold that is not rational.** -/
theorem exists_not_rational :
    ∃ (F : Poly) (hF : F.IsHomogeneous 3), F ≠ 0 ∧ Smooth (toSpec hF) ∧
      ¬ Scheme.BirationalOver (toSpec hF)
          (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
  sorry

/-- The monomials of degree 3 in six variables. -/
abbrev CubicMonomial := {d : Fin 6 →₀ ℕ // d.degree = 3}

/-- **A very general complex cubic fourfold is not rational.** -/
theorem very_general_not_rational :
    ∃ G : ℕ → MvPolynomial CubicMonomial ℂ, (∀ i, G i ≠ 0) ∧
      ∀ (F : Poly) (hF : F.IsHomogeneous 3), F ≠ 0 → Smooth (toSpec hF) →
        (∀ i, MvPolynomial.eval (fun d => F.coeff d.1) (G i) ≠ 0) →
          ¬ Scheme.BirationalOver (toSpec hF)
              (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
  sorry

end CubicFourfold
