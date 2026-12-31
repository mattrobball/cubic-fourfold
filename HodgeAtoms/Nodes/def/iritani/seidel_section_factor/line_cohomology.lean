module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.b0f409e73fd087b8c2b5a479
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.RepresentationTheory.WeightSpace

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The action on actual H⁰ and H¹ of O(-α) with fiber weights αλ at zero and α(λ+z) at
infinity. In the existing Čech monomial bases, v₁^a₀v₂^a₁ has character t^α s^(-a₁).
Here q=false denotes H⁰ and q=true denotes H¹. -/
@[blueprint "seidel_line_cohomology_action"]
def seidelLineCohomologyAction (α : ℤ) (q : Bool) :
    Representation ℂ (Bool → ℂˣ)
      (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (-α))
        (if q then 1 else 0)) := by
  classical
  let diagonal {ι M : Type} [AddCommGroup M] [Module ℂ M]
      (basis : Module.Basis ι ℂ M) (exponent : ι → ℤ) :
      Representation ℂ (Bool → ℂˣ) M := {
    toFun := fun t => basis.constr ℂ (fun a =>
      (((t true : ℂˣ) ^ α * (t false) ^ (-exponent a) : ℂˣ) : ℂ) • basis a)
    map_one' := by
      apply basis.ext
      intro a
      simp
    map_mul' := by
      intro s t
      apply basis.ext
      intro a
      simp [mul_zpow, smul_smul, mul_assoc, mul_comm, mul_left_comm] }
  have hOver :
      (⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ
          ((MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 0)))⟩ :
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Over (Spec (.of ℂ))) =
      Proj.polynomialOver ℂ (Fin 2) := by
    cases h : Proj.polynomialOver ℂ (Fin 2) with
    | ofHom f =>
      have hf : f = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) := by
        have h' := Proj.over_polynomial ℂ (Fin 2)
        change CategoryTheory.over _ _ (Proj.polynomialOver ℂ (Fin 2)) = _ at h'
        rw [h] at h'
        exact h'
      rw [hf, Proj.toSpecCoeff_def]
  have hBase :
      (LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).1 ∧
        Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).1) = ⊤) ∧
      (LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).2 ∧
        Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).2) = ⊤) := by
    refine Eq.ndrec (motive := fun (inst :
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Over (Spec (.of ℂ))) =>
        letI := inst
        (LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).1 ∧
          Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).1) = ⊤) ∧
        (LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).2 ∧
          Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).2) = ⊤))
      ⟨(monomial_cech_cohomology_one (-α)).2.1, (monomial_cech_cohomology_one (-α)).2.2.1⟩ hOver
  cases q with
  | false =>
    exact diagonal
      (Module.Basis.mk hBase.1.1 hBase.1.2.ge) (fun a => a.val 1)
  | true =>
    exact diagonal
      (Module.Basis.mk hBase.2.1 hBase.2.2.ge) (fun a => a.val 1)

/-- The actual cohomology eigenspace of the character (α,b). -/
@[blueprint "seidel_line_cohomology_weight_space"]
def seidelLineCohomologyWeightSpace (α b : ℤ) (q : Bool) :
    Submodule ℂ (Scheme.Modules.Cohomology
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (-α))
      (if q then 1 else 0)) :=
  (seidelLineCohomologyAction α q).weightSpace {
    toFun := fun t => (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ)
    map_one' := by simp
    map_mul' := by
      intro s t
      simp [mul_zpow, mul_assoc, mul_comm, mul_left_comm] }

end HodgeAtoms
