module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

/- The pair consisting of the exterior tensor product of the two Serre twists on
the product of projective spaces and its tautological evaluation section. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section"]
noncomputable def «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section» :=
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let S := SymmetricAlgebra ℂ Vdual
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
  let P := pullback PV.hom P5.hom
  let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
  let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
  let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  have memS1 (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let F : P.Modules := (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
  let G : P.Modules := (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
  let T :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
      P F G
  let result : Σ L : P.Modules, Γ(L, ⊤) := by
    refine ⟨T.1, ?_⟩
    exact ∑ e : E,
      T.2 ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
            (Proj.twistingSheaf 𝒜 1)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨ιS (dualForm e.1), memS1 (dualForm e.1)⟩))
        (((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
            (Proj.twistingSheaf ℬ 3)).app ⊤
          (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
            ⟨MvPolynomial.monomial e.1 (1 : ℂ),
              (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩))
  result
