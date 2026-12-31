module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open CategoryTheory in

@[blueprint "def.parameter_space_of_cubics.cubic_hypersurface"]
noncomputable def «def.parameter_space_of_cubics.cubic_hypersurface»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) × Prop := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let S := scheme_hypersurface_subscheme (MvPolynomial (Fin 6) ℂ) 𝒜 F 3 hhom
  let H : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    CategoryTheory.Over.mk
      (S.ι ≫ (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) 𝒜).hom)
  exact (H, AlgebraicGeometry.Smooth H.hom)
