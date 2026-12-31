module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra



/-- The cubic product chart agrees with the map of the affine chart pullback after
identifying that pullback with the spectrum of the tensor product. -/
theorem universalCubicChartImmersion_eq_pullback_map
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let coeff := (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 k.1).toLinearMap
    let a := SymmetricAlgebra.ι ℂ Vdual coeff
    let A := Away 𝒜 a
    let B := Away ℬ (MvPolynomial.X i)
    letI : Algebra ℂ A := HomogeneousLocalization.algebra 𝒜 (.powers a)
    letI : Algebra ℂ B := HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let ha := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual coeff
    let hb := MvPolynomial.isHomogeneous_X ℂ i
    let iA : Spec (.of A) ⟶ PV.left := Proj.awayι 𝒜 a ha Nat.one_pos
    let iB : Spec (.of B) ⟶ P5.left := Proj.awayι ℬ (MvPolynomial.X i) hb Nat.one_pos
    let hA : Spec.algebraMap ℂ A ≫ 𝟙 _ = iA ≫ PV.hom := by
      rw [Category.comp_id]
      exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual ha Nat.one_pos).symm
    let hB : Spec.algebraMap ℂ B ≫ 𝟙 _ = iB ≫ P5.hom := by
      rw [Category.comp_id]
      exact (Proj.awayι_toSpecCoeff ℬ hb Nat.one_pos).symm
    universalCubicChartImmersion k i =
      (pullbackSpecIso ℂ A B).inv ≫ pullback.map _ _ PV.hom P5.hom iA iB (𝟙 _) hA hB := by
  intro V Vdual 𝒜 ℬ PV P5 coeff a A B ha hb iA iB hA hB
  change TauCeti.AlgebraicGeometry.tensorProductChart
      (IsPullback.of_hasPullback PV.hom P5.hom) hA hB = _
  apply pullback.hom_ext
  · rw [TauCeti.AlgebraicGeometry.tensorProductChart_fst, Category.assoc, pullback.lift_fst,
      ← Category.assoc, pullbackSpecIso_inv_fst]
  · rw [TauCeti.AlgebraicGeometry.tensorProductChart_snd, Category.assoc, pullback.lift_snd,
      ← Category.assoc, pullbackSpecIso_inv_snd]
    rfl


/-- The left scheme of the universal hypersurface is the zero scheme of the
evaluation section for any local-triviality witness. -/
@[blueprint "def.parameter_space_of_cubics.universal_hypersurface.left_eq_zero_scheme"]
theorem universal_hypersurface_left_eq_zero_scheme :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    ∀ hInv : ∀ x : P, ∃ U : P.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf),
      «def.parameter_space_of_cubics.universal_hypersurface».left =
        «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
          P L hInv σ := by
  intro PV ℬ P5 P L σ hInv
  exact universalHypersurface_left.trans
    (HodgeAtoms.sectionZeroScheme_eq_subscheme P L hInv σ).symm
