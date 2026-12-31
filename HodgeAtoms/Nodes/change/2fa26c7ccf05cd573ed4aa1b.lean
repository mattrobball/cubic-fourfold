module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Assemble finite-stage descendant coefficients for the rank-one complex Borel
models, given a common degree bound and restriction compatibility of the full coefficients.
In degree `q`, use stage `q` as in `borelCohomology`. -/
@[blueprint "change.2fa26c7ccf05cd573ed4aa1b"]
def tequivariantGromovWittenDescendantTheory
    {D β : Type*} [Zero D] [DecidableEq D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (stages : ∀ s, FiniteBorelDescendantStage classes n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (gamma : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y j))) (k : Fin n → ℕ)
    (bound : ℕ) :
    let insertionAt := fun s =>
      DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Y s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Y s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Y j s hj).op).hom
              (finiteBorelCohomologyStability Y j s j hj (by omega))).symm.toLinearMap)
    let value := fun s =>
      finiteBorelDescendantCoefficient d classes numerical represented support
        (stages s) (fun i => insertionAt s (gamma i)) k
    (∀ s q, q ≤ 2 * s → bound < q → value s q = 0) →
    (∀ s t q (hst : s ≤ t), q ≤ 2 * s →
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (value t q) = value s q) →
    DirectSum ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit q)) := by
  intro insertionAt value _bounded _compatible
  let comparison := (betti_hc_cochain_comparison ℂ).choose
  exact ∑ q ∈ Finset.range (bound + 1),
    DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
      ((HomologicalComplex.homologyMap (comparison (borelApproximation PUnit q)).inv q).hom
        (value q q))

end HodgeAtoms
