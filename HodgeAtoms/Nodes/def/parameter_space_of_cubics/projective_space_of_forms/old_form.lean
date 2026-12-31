module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- Bridge to the old form: the projective scheme of cubic forms is `Proj` of `Sym_ℂ V∨` with the
symmetric-degree grading, over `Spec ℂ` through `Proj.toSpecZero` followed by the map
induced by `ℂ → (degree-0 part)`. -/
@[blueprint "projective_space_of_forms_old_form"]
theorem projectiveSpaceOfForms_eq_toSpecZero :
    «def.parameter_space_of_cubics.projective_space_of_forms» =
      let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      let Vdual := V →ₗ[ℂ] ℂ
      let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
      letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
      Over.mk (Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0)))) := by
  rw [«def.parameter_space_of_cubics.projective_space_of_forms», TauCeti.SymmetricAlgebra.projToSpec_def]
