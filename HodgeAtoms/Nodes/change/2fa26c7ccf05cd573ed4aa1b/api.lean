module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b»
import all HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b»

public section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- The assembled coefficient is the sum over degrees of its comparison terms. -/
theorem tequivariantGromovWittenDescendantTheory_apply
    {D β : Type*} [Zero D] [DecidableEq D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (stages : ∀ s, FiniteBorelDescendantStage classes n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (gamma : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y j)))
    (k : Fin n → ℕ) (bound : ℕ) :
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
    ∀ (bounded : ∀ s q, q ≤ 2 * s → bound < q → value s q = 0)
      (compatible : ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
        cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (value t q) = value s q),
      tequivariantGromovWittenDescendantTheory d classes numerical represented support Y stages
        gamma k bound bounded compatible =
        ∑ q ∈ Finset.range (bound + 1),
          DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
            ((HomologicalComplex.homologyMap
              ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit q)).inv q).hom
              (value q q)) := by
  intro insertionAt value bounded compatible
  rfl

end HodgeAtoms
