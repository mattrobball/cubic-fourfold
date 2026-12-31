module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Lift an ordinary homogeneous basis along surjective fibre restrictions,
using the canonical unit as the lift at the distinguished index. -/
theorem exists_borelHomogeneousLifts_with_one (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hs : ∀ k, Function.Surjective (borelStageRes (ComplexPoint Y.over) k k)) :
    let Z := ComplexPoint Y.over
    let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
    let O := fun k : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing Z ℂ))
      (deg : Fin N → ℕ) (c : Fin N → BorelCohomologyRing Z ℂ),
      (∃ u, c u = 1) ∧ ∀ i, ∃ (x : A (deg i)) (y : O (deg i)),
        c i = DirectSum.of A (deg i) x ∧ b i = DirectSum.of O (deg i) y ∧
        borelStageRes Z (deg i) (deg i) x = y := by
  intro Z A O
  obtain ⟨N, b, deg, u, bu, du, hb⟩ := exists_homogeneousBasis_with_one Y
  have lift : ∀ i, ∃ x : A (deg i),
      b i = DirectSum.of O (deg i) (borelStageRes Z (deg i) (deg i) x) ∧
      (i = u → DirectSum.of A (deg i) x = 1) := by
    intro i
    by_cases hi : i = u
    · subst i
      rw [du, bu, one_ordinaryCohomologyRing Z]
      refine ⟨(borelApproximation Z 0).singularCohomologyZeroOne (k := ℂ), ?_, ?_⟩
      · rw [borelStageRes_apply]
        exact congrArg (DirectSum.of O 0)
          (TauCeti.singularCohomologyMap_singularCohomologyZeroOne
            (k := ℂ) (borelFibreInclusion Z 0)).symm
      · intro _
        exact (congrArg (DirectSum.of A 0) (borelCohomologyGRing_one ℂ Z).symm).trans
          (DirectSum.one_def A).symm
    obtain ⟨y, hy⟩ := hb i
    obtain ⟨x, hx⟩ := hs (deg i) y
    refine ⟨x, ?_, fun h => (hi h).elim⟩
    exact hy.trans (congrArg (DirectSum.of O (deg i)) hx.symm)
  choose x hx using lift
  exact ⟨N, b, deg, fun i => DirectSum.of A (deg i) (x i), ⟨u, (hx u).2 rfl⟩,
    fun i => ⟨x i, _, rfl, (hx i).1, rfl⟩⟩

end HodgeAtoms
