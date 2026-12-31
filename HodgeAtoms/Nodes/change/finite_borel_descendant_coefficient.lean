module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))
/-- Apply specified degree-lowering Chow operators and integrate the resulting
evaluation cycles over a finite base. -/
@[blueprint "finite_borel_descendant_coefficient"]
def finiteBorelDescendantCoefficient
    {D β : Type*} [Zero D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (_support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma : Fin n → DirectSum ℕ (Hβ : Y)) (k : Fin n → ℕ) :
    DirectSum ℕ (fun j => ↥(Cohomology ℂ B j)) := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  let P := stage.P
  let X := TopCat.of (ComplexPoint P)
  let pullback := fun i =>
    DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : X)) fun j =>
      (DirectSum.lof ℂ ℕ (Hβ : X) j).comp
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
          (stage.pr i).op).hom)
  let insertions := (List.ofFn fun i => pullback i (gamma i)).prod
  exact if d = 0 ∧ n < 3 then 0
  else ∑ c : classes,
    let powers := (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten
    let vir := (Equiv.ofBijective _ (stage.homotopy c)).symm (stage.cone c)
    let capped := powers.foldl
      (fun (cycle : Σ t, rationalChowGroup (stage.M c).X t) i =>
        ⟨cycle.1 - 1, stage.psi c i cycle.1 cycle.2⟩) ⟨stage.v c + a, vir⟩
    if ht : 0 ≤ capped.1 then by
      let t := capped.1.toNat
      have hcast : (t : ℤ) = capped.1 := Int.toNat_of_nonneg ht
      let pushed := chowProperPushforward ℂ (t : ℤ) (stage.hM c) stage.hP (stage.ev c) (stage.proper c)
        (hcast.symm ▸ capped.2)
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose
      let schemeCycle := (e.toIntLinearEquiv.toLinearMap.baseChange ℚ) pushed
      let z : Homology ℚ X (2 * t) := projectiveCycleClass P (t : ℤ) schemeCycle
      exact virtualBorelPushforward ℂ b (2 * t) stage.orientation stage.p (qToCHomology X (2 * t) z) insertions
    else 0

end HodgeAtoms
