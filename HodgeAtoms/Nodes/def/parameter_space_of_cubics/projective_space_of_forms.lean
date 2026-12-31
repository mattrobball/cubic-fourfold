module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-- The projective scheme of cubic forms `P(V) = Proj (Sym_ℂ V∨)` over `Spec ℂ`, where `V` is the
space of complex cubic forms in six variables: Tau Ceti's structure morphism
`Proj (Sym_ℂ V∨) ⟶ Spec ℂ`, as an object over `Spec ℂ`. -/
@[blueprint "def.parameter_space_of_cubics.projective_space_of_forms"]
noncomputable def «def.parameter_space_of_cubics.projective_space_of_forms» :
    CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
  CategoryTheory.Over.mk
    (TauCeti.SymmetricAlgebra.projToSpec ℂ
      (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ))
