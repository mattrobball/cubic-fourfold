module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra


/-- The standard open immersion of a product of basic affine charts into the
fiber product `P(V) ×_{Spec C} P^5_C`. -/
@[blueprint "def.parameter_space_of_cubics.universal_hypersurface.chart_immersion"]
noncomputable def universalCubicChartImmersion
    (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 :=
      TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i))) ⟶
      pullback
        («def.parameter_space_of_cubics.projective_space_of_forms»).hom
        (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ).hom := by
  dsimp only
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let S := SymmetricAlgebra ℂ Vdual
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 :=
    TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
  let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  have memS1 (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  have memX : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
    MvPolynomial.isHomogeneous_X _ _
  letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  let iA : Spec (.of (Away 𝒜 (ιS (dualForm k.1)))) ⟶ PV.left :=
    Proj.awayι 𝒜 (ιS (dualForm k.1)) (memS1 (dualForm k.1)) Nat.one_pos
  let iB : Spec (.of (Away ℬ (MvPolynomial.X i))) ⟶ P5.left :=
    Proj.awayι ℬ (MvPolynomial.X i) memX Nat.one_pos
  have hA : Spec.algebraMap ℂ (Away 𝒜 (ιS (dualForm k.1))) ≫ 𝟙 _ = iA ≫ PV.hom := by
    rw [Category.comp_id]
    exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual (memS1 _) Nat.one_pos).symm
  have hB : Spec.algebraMap ℂ (Away ℬ (MvPolynomial.X i)) ≫ 𝟙 _ = iB ≫ P5.hom := by
    rw [Category.comp_id]
    exact (Proj.awayι_toSpecCoeff ℬ memX Nat.one_pos).symm
  exact TauCeti.AlgebraicGeometry.tensorProductChart
    (IsPullback.of_hasPullback PV.hom P5.hom) hA hB



