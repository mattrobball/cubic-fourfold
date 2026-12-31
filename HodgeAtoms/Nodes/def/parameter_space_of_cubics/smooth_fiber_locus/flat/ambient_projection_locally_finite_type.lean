module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory Limits

public section

/-- The projection `P(V) ×_{Spec ℂ} P^5_ℂ → P(V)` is locally of finite type, being a base change
of the structure morphism `P^5_ℂ → Spec ℂ`. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.ambient_projection_locally_finite_type"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.ambient_projection_locally_finite_type» :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    LocallyOfFiniteType (pullback.fst PV.hom P5.hom) := by
  intro PV ℬ P5
  let _ : GradedRing ℬ := MvPolynomial.gradedAlgebra
  have : IsScalarTower ℂ (ℬ 0) (MvPolynomial (Fin 6) ℂ) :=
    ⟨fun c x y => by
      change ((c • x : ℬ 0) : MvPolynomial (Fin 6) ℂ) * y = c • ((x : MvPolynomial (Fin 6) ℂ) * y)
      rw [Submodule.coe_smul, smul_mul_assoc]⟩
  have hA : Algebra.FiniteType (ℬ 0) (MvPolynomial (Fin 6) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (ℬ 0) (MvPolynomial (Fin 6) ℂ)
  have h0 : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0)))) := by
    have hsurj : Function.Surjective (algebraMap ℂ (ℬ 0)) := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ (1 : Submodule ℂ (MvPolynomial (Fin 6) ℂ)) := by
        rwa [← MvPolynomial.homogeneousSubmodule_zero]
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hx'
      exact ⟨c, Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul])⟩
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ hsurj
  have hP5 : LocallyOfFiniteType P5.hom := by
    dsimp [P5, relativeProjOverComplex]
    rw [Proj.toSpecCoeff_def]
    infer_instance
  infer_instance
