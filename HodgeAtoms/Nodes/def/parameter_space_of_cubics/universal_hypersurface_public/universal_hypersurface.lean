module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra




/-- The universal cubic hypersurface, with its projection to the projective space
of cubic forms. The line bundle and section are the tautological evaluation
pair built from the Serre twisting sheaves; the ideal sheaf is the zero-scheme
ideal of that section, and the subscheme is the zero scheme. -/
@[blueprint "def.parameter_space_of_cubics.universal_hypersurface"]
noncomputable def «def.parameter_space_of_cubics.universal_hypersurface» :
    Over («def.parameter_space_of_cubics.projective_space_of_forms»).left := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
  let P := pullback PV.hom P5.hom
  let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
  let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
  let I := HodgeAtoms.sectionZeroSchemeIdeal P L σ
  exact Over.mk (I.subschemeι ≫ pullback.fst PV.hom P5.hom)

/-- The underlying scheme of the universal hypersurface is the zero scheme of
the evaluation section, i.e. the subscheme of its section ideal. -/
theorem universalHypersurface_left :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    «def.parameter_space_of_cubics.universal_hypersurface».left =
      (HodgeAtoms.sectionZeroSchemeIdeal P L σ).subscheme := by
  rfl

