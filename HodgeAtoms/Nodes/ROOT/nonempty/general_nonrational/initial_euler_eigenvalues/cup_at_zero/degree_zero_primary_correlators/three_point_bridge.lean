module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import Mathlib.Data.Fin.Tuple.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The mixed Kronecker pairing of the degree-`2N` triple cup against the rational
fundamental class equals integration over `Y` of the transported triple cup. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.three_point_bridge"]
theorem three_point_bridge (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap]
    (α β γ : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    let TY := TopCat.of (ComplexPoint Y.over)
    letI : DirectSum.GSemiring (fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
      singularCohomologyGSemiring TY ℂ
    let γ3 : Fin 3 → ⨁ r : ℕ, ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      ![α, β, γ]
    let fundamentalQ := rationalFundamentalClass N Y.over
    let cup := externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ3
    let topDegree := DirectSum.component ℂ ℕ
      (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * N)
    mixedKroneckerPairing ℂ TY (2 * N) (topDegree cup) fundamentalQ =
      integration N Y.over
        (DirectSum.lmap (fun r =>
          (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
          (α * β * γ)) := by
  let TY : TopCat := TopCat.of (ComplexPoint Y.over)
  have hcup : externalCupProduct ℂ 3 (fun _ => 𝟙 TY) ![α, β, γ] = α * β * γ :=
    externalCupProduct_id_three TY α β γ
  have htop : (cochainModelComparison ℂ TY (2 * N)).hom
      ((DirectSum.lmap (fun r =>
        (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
        (α * β * γ)) (2 * N)) =
      DirectSum.component ℂ ℕ
        (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * N)
        (α * β * γ) := by
    rw [DirectSum.lmap_apply, DirectSum.apply_eq_component (R := ℂ)]
    exact ConcreteCategory.congr_hom (cochainModelComparison ℂ TY (2 * N)).inv_hom_id _
  show mixedKroneckerPairing ℂ TY (2 * N)
      (DirectSum.component ℂ ℕ
        (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * N)
        (externalCupProduct ℂ 3 (fun _ => 𝟙 TY) ![α, β, γ]))
      (rationalFundamentalClass N Y.over) =
    integration N Y.over
      (DirectSum.lmap (fun r =>
        (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
        (α * β * γ))
  rw [hcup, integration_eq_mixedKroneckerPairing, htop]

end HodgeAtoms
