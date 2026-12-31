module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint

public section

open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The point represented by a nonzero cubic lies in the chart of a nonzero coefficient. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.point_in_chart"]
theorem cubicFiber_point_in_chart
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b)
    (k : { d : Fin 6 →₀ ℕ // d.degree = 3 }) (hk : F.coeff k.1 ≠ 0) :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    (b.base (IsLocalRing.closedPoint ℂ) : Proj 𝒜) ∈
      Proj.basicOpen 𝒜 (ιS (dualForm k.1)) := by
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let S := SymmetricAlgebra ℂ Vdual
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  let p : Proj 𝒜 := b.base (IsLocalRing.closedPoint ℂ)
  change p ∈ Proj.basicOpen 𝒜 (ιS (dualForm k.1))
  rw [Proj.mem_basicOpen]
  intro hmem
  have hS : ιS (dualForm k.1) ∈ 𝒜 1 := by
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)
  have hzero := (hb.2 1 (ιS (dualForm k.1)) hS).mp hmem
  have hcoeff : F.coeff k.1 =
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩)
        (ιS (dualForm k.1)) := by
    dsimp [dualForm, ιS]
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply]
    exact (TauCeti.homogeneousCoeffCLM_apply k.1 ⟨F, hhom⟩).symm
  exact hk (hcoeff.trans hzero)

end
