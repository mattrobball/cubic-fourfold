module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Restriction to a finite stage acts on each component separately. -/
theorem borelStageRestriction_apply (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (x : BorelCohomologyRing Z ℂ) (q : ℕ) :
    (borelStageRestriction Z s x) q = borelStageComponent Z s q (x q) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of j y =>
    refine (DFunLike.congr_fun (borelStageRestriction_of Z s j y) q).trans ?_
    by_cases h : q = j
    · subst h
      rw [DirectSum.of_eq_same]
      exact DirectSum.of_eq_same q _
    · refine Eq.trans ?_ ((congrArg (borelStageComponent Z s q) (DirectSum.of_eq_of_ne
        (β := borelRingFamily Z) j q y h)).trans (map_zero _)).symm
      exact DirectSum.of_eq_of_ne j q _ h

/-- In a graded ring the low components of a product depend on the low components only. -/
theorem directSum_mul_apply_eq_zero_of_low {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
    [DirectSum.GSemiring A] (a z : DirectSum ℕ A) (s : ℕ) (hz : ∀ i ≤ s, z i = 0) :
    ∀ i ≤ s, (a * z) i = 0 := by
  classical
  intro i hi
  rw [← DirectSum.sum_support_of z, Finset.mul_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjs : s < j := by
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hj) (hz j (not_lt.mp h))
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul]; rfl
  | of k y =>
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, hx, hy, add_zero]

/-- The restriction of the descendant integral to stage `s` agrees with the coefficient computed on
that stage in all degrees up to `s`. -/
theorem borelStageRestriction_geometricBorelDescendantIntegral
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) (st mk co) (s q : ℕ)
    (hq : q ≤ s) :
    (borelStageRestriction PUnit.{1} s (geometricBorelDescendantIntegral Y n d v a st mk co)) q =
      (cohomologyInvTotal (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (st s)
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a)) q := by
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (ins : Fin n → H) (s : ℕ) :
      (fun j => insertionAt s (ins j)) =
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  have hc : ∀ (s t q : ℕ) (hst : s ≤ t), q ≤ 2 * s →
      cohomologyMap ℂ q (finiteModelInclusion PUnit.{1} s t hst) ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (st t)
        (fun j => borelStageRestriction (ComplexPoint Y.over) t (v j)) a) q) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (st s)
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a) q := by
    intro s t q hst hq
    have h := co s t q hst hq
    change cohomologyMap ℂ q (finiteModelInclusion PUnit.{1} s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (st t)
          (fun j => insertionAt t (v j)) a) q) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (st s)
        (fun j => insertionAt s (v j)) a) q at h
    rw [hat v t, hat v s] at h
    exact h
  rw [borelStageRestriction_apply, cohomologyInvTotal_apply,
    geometricBorelDescendantIntegral_component Y n d v a st mk co q,
    cohomologyModelInvFun_eq_comparison]
  by_cases h : s ≤ q
  · rw [borelStageComponent_of_le h]
    exact (cohomologyModelInvFun_naturality (finiteModelInclusion PUnit.{1} s q h) q _).symm.trans
      (congrArg _ (hc s q q h (by omega)))
  · rw [borelStageComponent_of_lt h]
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (LinearEquiv.ofBijective_apply _ _).symm
    exact (congrArg _ (hc q s q (by omega) (by omega)).symm).trans
      (cohomologyModelInvFun_naturality (finiteModelInclusion PUnit.{1} q s (by omega)) q _)

end HodgeAtoms
