module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_cup_graded_comm
public import StacksFrontier.Algebra.DirectSum.RangeGrading

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- A linear equivalence between two degree components of a graded type, induced by an
equality of their natural number degrees. -/
noncomputable def gradedCastEquiv (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    [∀ n, Module ℂ (C n)] {a b : ℕ} (h : a = b) : C a ≃ₗ[ℂ] C b where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  map_add' := by
    intro x y
    subst h
    rfl
  map_smul' := by
    intro c x
    subst h
    rfl
  left_inv := by
    intro x
    subst h
    rfl
  right_inv := by
    intro y
    subst h
    rfl

/-- Restriction of Borel cohomology to the fibre `Y`, degreewise by the fibre inclusion. -/
noncomputable def borelGlobalRes (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    BorelCohomologyRing Z ℂ →ₗ[ℂ] OrdinaryCohomologyRing Z ℂ :=
  DirectSum.toModule ℂ ℕ (OrdinaryCohomologyRing Z ℂ) fun j =>
    (DirectSum.lof ℂ ℕ (fun k : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) j).comp
      (borelStageRes Z j j)

/-- The global Gysin boundary `H^m(Y) → H^{m-1}_T(Y)` assembled degreewise from
`borelStageDel` at stage `m+1`. -/
noncomputable def borelGlobalDel (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    OrdinaryCohomologyRing Z ℂ →ₗ[ℂ] BorelCohomologyRing Z ℂ :=
  DirectSum.toModule ℂ ℕ (BorelCohomologyRing Z ℂ) fun m =>
    if hm : m = 0 then 0 else
      let hcast : m = (m - 1) + 1 := by omega
      let eCast :
          (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m →ₗ[ℂ]
            (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((m - 1) + 1) :=
        (gradedCastEquiv
          (fun d : ℕ => (TopCat.of Z).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) hcast).toLinearMap
      let hdel : (m - 1) + 1 ≤ 2 * (m + 1) := by omega
      let delStage := borelStageDel Z (m + 1) (m - 1) hdel
      let hstab : m - 1 ≤ m + 1 := by omega
      let stab := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z (m - 1) (m + 1) hstab).toLinearMap
      (DirectSum.lof ℂ ℕ (fun j : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) (m - 1)).comp
        (stab.comp (delStage.comp eCast))

end HodgeAtoms
