module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Countable
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the product of basic affine charts indexed by a degree-three monomial `k`
and a coordinate `i`, the tautological evaluation `id : V → V` dehomogenizes to
this element of the tensor product of `HomogeneousLocalization.Away` rings. -/
@[blueprint "def.parameter_space_of_cubics.universal_hypersurface.chart_equation"]
noncomputable def universalCubicChartEquation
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
    Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i) := by
  dsimp only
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
  letI : Fintype {d : Fin 6 →₀ ℕ // d.degree = 3} :=
    (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  have memS1 (ψ : Vdual) : ιS ψ ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  have memX : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
    MvPolynomial.isHomogeneous_X _ _
  letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  exact ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
    Away.mk 𝒜 (memS1 (dualForm k.1)) 1 (ιS (dualForm e.1))
      (memS1 (dualForm e.1)) ⊗ₜ
    Away.mk ℬ memX 3 (MvPolynomial.monomial e.1 (1 : ℂ))
      (MvPolynomial.isHomogeneous_monomial 1 e.2)




