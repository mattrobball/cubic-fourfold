module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.positive_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_scalar.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit
import Mathlib.Algebra.Polynomial.BigOperators

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- **Single-stage reduction for polynomial contact relations on Borel correlators.**
To prove `∑ j ∈ sIdx, c j * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0` for all `q`, all
primary lists `xs` of length `n`, and all `b`, it suffices to check the corresponding
scalar-expanded linear relation on one arbitrary geometric Borel stage `stage` for each
`st ≥ 2` and each represented homology class `β` over `δ`, allowing an arbitrary extra factor
`lamSt ^ eLam` (which cancels automatically in the polynomial ring `ℂ[λ]`). -/
theorem correlator_contact_relation_of_last_stage
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (δ : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    {Idx : Type*} (sIdx : Finset Idx) (k i : Idx → ℕ) (c : Idx → Polynomial ℂ) (eLam : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ (E : H),
      (∀ (st : ℕ), 2 ≤ st →
        ∀ (β : representedStableMapNumericalFiber Y δ)
          (stage : FiniteBorelDescendantStage PUnit.{1} (n + 1) st (2 * st)
            (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st)),
          IsGeometricStableMapBorelStage Y (n + 1) β.val.2 st stage →
          ∀ (q : ℕ)
            (gam : Fin (n + 1) → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) st)),
          let lamSt := borelStageRestriction (ComplexPoint Y.over) st
            (borelLambda (ComplexPoint Y.over) ℂ)
          let ESt := borelStageRestriction (ComplexPoint Y.over) st E
          ∑ j ∈ sIdx, ∑ r ∈ (c j).support,
            ((c j).coeff r : ℂ) •
              finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
                (fun _ => δ) (fun _ => True) (by intro _; simp)
                (stage.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
                (Function.update gam (Fin.last n)
                  (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n)))
                (fun idx => if idx.val = n then q + k j else 0) = 0) →
      ∀ (q : ℕ) (xs : List H), xs.length = n → ∀ (b : H),
        ∑ j ∈ sIdx, c j * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0 := by
  classical
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B cor hcor E hstage q xs hxs b
  have hXpow_ne : (Polynomial.X : Polynomial ℂ) ^ eLam ≠ 0 :=
    pow_ne_zero eLam Polynomial.X_ne_zero
  apply mul_left_cancel₀ hXpow_ne
  rw [mul_zero, Finset.mul_sum]
  have hsum_eq :
      ∑ j ∈ sIdx, Polynomial.X ^ eLam * (c j * cor δ (q + k j) xs (E ^ (i j + 1) * b)) =
      ∑ j ∈ sIdx, (Polynomial.X ^ eLam * c j) * cor δ (q + k j) xs (E ^ (i j + 1) * b) :=
    Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [hsum_eq]
  have hlen : ∀ y : H, (xs ++ [y]).length = n + 1 := fun _ => by simp [hxs]
  let ins : Idx → Fin (n + 1) → H := fun j idx =>
    (xs ++ [(Polynomial.X * (Polynomial.X ^ eLam * c j)) • (E ^ (i j + 1) * b)]).get
      (Fin.cast (hlen _).symm idx)
  refine geometricBorelDescendant_sum_zero_of_positive_stages Y (n + 1) δ sIdx
    (fun j => (Polynomial.X ^ eLam * c j) * cor δ (q + k j) xs (E ^ (i j + 1) * b))
    ins (fun j idx => if idx.val = n then q + k j else 0) ?_ ?_
  · intro j
    let y := (Polynomial.X * (Polynomial.X ^ eLam * c j)) • (E ^ (i j + 1) * b)
    have hv := hcor.2 δ (q + k j) xs y
    have he : cor δ (q + k j) xs y =
        Polynomial.X * ((Polynomial.X ^ eLam * c j) * cor δ (q + k j) xs (E ^ (i j + 1) * b)) := by
      dsimp only [y]
      rw [map_smul, smul_eq_mul, mul_assoc]
    rw [← he]
    have hv' := IsGeometricBorelDescendantValue.cast_fin Y (hlen y) δ (xs ++ [y]).get
      (fun idx => if idx.val = xs.length then q + k j else 0) _ hv
    have hpow_eq : (fun idx : Fin (n + 1) =>
        if (Fin.cast (hlen y).symm idx).val = xs.length then q + k j else 0) =
        (fun idx : Fin (n + 1) => if idx.val = n then q + k j else 0) := by
      funext idx
      simp [hxs]
    simpa only [hpow_eq] using hv'
  · intro st hst stages hmark
    simp only [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex δ
      (representedStableMapNumericalFiber Y δ)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases hne : sIdx.Nonempty
    · obtain ⟨j0, hj0⟩ := hne
      let stage0 : FiniteBorelDescendantStage PUnit.{1} (n + 1) st (2 * st)
          (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st) :=
        (stages j0).reindex (fun _ : PUnit.{1} => β)
      have hstage0 : IsGeometricStableMapBorelStage Y (n + 1) β.val.2 st stage0 := hmark j0 β
      let lamSt := borelStageRestriction (ComplexPoint Y.over) st
        (borelLambda (ComplexPoint Y.over) ℂ)
      let ESt := borelStageRestriction (ComplexPoint Y.over) st E
      let bSt := borelStageRestriction (ComplexPoint Y.over) st b
      let gam : Fin (n + 1) → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) st) :=
        fun idx =>
          if idx = Fin.last n then bSt
          else borelStageRestriction (ComplexPoint Y.over) st
            ((xs ++ [(0 : H)]).get (Fin.cast (hlen 0).symm idx))
      have hres_one : borelStageRestriction (ComplexPoint Y.over) st (1 : H) = 1 := by
        rw [← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
        exact borelStageRestriction_one (ComplexPoint Y.over) st
      have hres_pow : ∀ (x : H) (m : ℕ),
          borelStageRestriction (ComplexPoint Y.over) st (x ^ m) =
            borelStageRestriction (ComplexPoint Y.over) st x ^ m := fun x m => by
        induction m with
        | zero => simp [hres_one]
        | succ m ih => rw [pow_succ, pow_succ, borelStageRestriction_mul, ih]
      have hres_poly : ∀ (p : Polynomial ℂ) (y : H),
          borelStageRestriction (ComplexPoint Y.over) st (p • y) =
            ∑ r ∈ p.support, (p.coeff r : ℂ) •
              (lamSt ^ r * borelStageRestriction (ComplexPoint Y.over) st y) := by
        intro p y
        have hp : p = ∑ r ∈ p.support, Polynomial.C (p.coeff r) * Polynomial.X ^ r :=
          p.as_sum_support_C_mul_X_pow
        have haeval : (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)) p =
            ∑ r ∈ p.support, (p.coeff r : ℂ) • (borelLambda (ComplexPoint Y.over) ℂ) ^ r := by
          conv_lhs => rw [hp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
        change borelStageRestriction (ComplexPoint Y.over) st
          ((Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)) p * y) = _
        rw [haeval, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_mul_assoc, map_smul, borelStageRestriction_mul, hres_pow]
      have hslot_zero : ∀ (a : Fin (n + 1) → ℕ),
          finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
            (fun _ => δ) (fun _ => True) (by intro _; simp)
            (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
            (Function.update gam (Fin.last n) 0) a = 0 := by
        intro a
        have h0 := finiteBorelDescendantCoefficient_slot_smul_scalar δ
          (Finset.univ : Finset PUnit.{1}) (fun _ => δ) (fun _ => True) (by intro _; simp)
          (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
          gam (Fin.last n) (0 : ℂ) 0 a
        simpa only [zero_smul] using h0
      have hslot_sum : ∀ (S : Finset ℕ)
          (w : ℕ → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) st))
          (a : Fin (n + 1) → ℕ),
          finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
            (fun _ => δ) (fun _ => True) (by intro _; simp)
            (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
            (Function.update gam (Fin.last n) (∑ x ∈ S, w x)) a =
          ∑ x ∈ S, finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
            (fun _ => δ) (fun _ => True) (by intro _; simp)
            (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
            (Function.update gam (Fin.last n) (w x)) a := by
        intro S w a
        induction S using Finset.induction_on with
        | empty => simp [hslot_zero a]
        | insert x S hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx,
            finiteBorelDescendantCoefficient_slot_add, ih]
      have hterm : ∀ j ∈ sIdx,
          finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
            (fun _ => δ) (fun _ => True) (by intro _; simp)
            ((stages j).reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => β))
            (fun idx => borelStageRestriction (ComplexPoint Y.over) st (ins j idx))
            (fun idx => if idx.val = n then q + k j else 0) =
          ∑ r ∈ (c j).support, ((c j).coeff r : ℂ) •
            finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
              (fun _ => δ) (fun _ => True) (by intro _; simp)
              (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
              (Function.update gam (Fin.last n)
                (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n)))
              (fun idx => if idx.val = n then q + k j else 0) := by
        intro j _
        -- Replace `stages j` with the single fixed stage `stage0`.
        have hstage_eq := isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique
          Y (n + 1) β.val.2 st ((stages j).reindex (fun _ : PUnit.{1} => β)) stage0
          (hmark j β) hstage0 (mixedStableMapVirtualClass_unique Y (n + 1) st β.val.2) δ
          (fun idx => borelStageRestriction (ComplexPoint Y.over) st (ins j idx))
          (fun idx => if idx.val = n then q + k j else 0)
        rw [FiniteBorelDescendantStage.reindex_reindex] at hstage_eq
        rw [hstage_eq]
        -- Rewrite the insertion vector as `Function.update gam (Fin.last n) (...)`.
        have hlast_val :
            borelStageRestriction (ComplexPoint Y.over) st (ins j (Fin.last n)) =
            ∑ r ∈ (c j).support, ((c j).coeff r : ℂ) •
              (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n)) := by
          have hins_last : ins j (Fin.last n) =
              (Polynomial.X * (Polynomial.X ^ eLam * c j)) • (E ^ (i j + 1) * b) := by
            simp [ins, hxs]
          rw [hins_last]
          have hpoly_eq : Polynomial.X * (Polynomial.X ^ eLam * c j) =
              c j * Polynomial.X ^ (eLam + 1) := by ring
          rw [hpoly_eq, mul_smul, hres_poly]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          have hpow_smul : (Polynomial.X ^ (eLam + 1) : Polynomial ℂ) • (E ^ (i j + 1) * b) =
              borelLambda (ComplexPoint Y.over) ℂ ^ (eLam + 1) * (E ^ (i j + 1) * b) := by
            change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ))
                (Polynomial.X ^ (eLam + 1)) * (E ^ (i j + 1) * b) = _
            rw [map_pow, Polynomial.aeval_X]
          rw [hpow_smul, borelStageRestriction_mul, borelStageRestriction_mul,
            hres_pow, hres_pow]
          have hgamlast : gam (Fin.last n) = bSt := by simp [gam]
          rw [hgamlast]
          change lamSt ^ r * (lamSt ^ (eLam + 1) * (ESt ^ (i j + 1) * bSt)) =
            lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * bSt
          rw [← mul_assoc, ← mul_assoc, ← pow_add, add_comm r (eLam + 1)]
        have hins_upd :
            (fun idx => borelStageRestriction (ComplexPoint Y.over) st (ins j idx)) =
            Function.update gam (Fin.last n)
              (∑ r ∈ (c j).support, ((c j).coeff r : ℂ) •
                (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n))) := by
          funext idx
          by_cases hidx : idx = Fin.last n
          · subst hidx
            rw [Function.update_self]
            exact hlast_val
          · rw [Function.update_of_ne hidx]
            have hlt : idx.val < xs.length := by
              have h1 : idx.val < n + 1 := idx.isLt
              have h2 : idx.val ≠ n := fun h => hidx (Fin.ext h)
              omega
            simp only [gam, ite_eq_right hidx, ins]
            congr 1
            simp [List.getElem_append_left hlt]
        rw [hins_upd]
        refine (hslot_sum (c j).support
          (fun r => ((c j).coeff r : ℂ) •
            (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n)))
          (fun idx => if idx.val = n then q + k j else 0)).trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        exact finiteBorelDescendantCoefficient_slot_smul_scalar δ
          (Finset.univ : Finset PUnit.{1}) (fun _ => δ) (fun _ => True) (by intro _; simp)
          (stage0.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
          gam (Fin.last n) ((c j).coeff r : ℂ)
          (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last n))
          (fun idx => if idx.val = n then q + k j else 0)
      rw [Finset.sum_congr rfl hterm]
      exact hstage st hst β stage0 hstage0 q gam
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- **Single-stage reduction for polynomial contact relations on Borel correlators.**
To prove `∑ j ∈ sIdx, c j * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0` for all `q`, all
primary lists `xs` of length `n + 1`, and all `b`, it suffices to check the corresponding
scalar-expanded linear relation on one arbitrary geometric Borel stage `stage` for each
`st ≥ 2` and each represented homology class `β` over `δ`, allowing an arbitrary extra factor
`lamSt ^ eLam` (which cancels automatically in the polynomial ring `ℂ[λ]`). -/
theorem correlator_contact_relation_of_single_stage
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (δ : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    {Idx : Type*} (sIdx : Finset Idx) (k i : Idx → ℕ) (c : Idx → Polynomial ℂ) (eLam : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ (E : H),
      (∀ (st : ℕ), 2 ≤ st →
        ∀ (β : representedStableMapNumericalFiber Y δ)
          (stage : FiniteBorelDescendantStage PUnit.{1} (n + 2) st (2 * st)
            (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st)),
          IsGeometricStableMapBorelStage Y (n + 2) β.val.2 st stage →
          ∀ (q : ℕ)
            (gam : Fin (n + 2) → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) st)),
          let lamSt := borelStageRestriction (ComplexPoint Y.over) st
            (borelLambda (ComplexPoint Y.over) ℂ)
          let ESt := borelStageRestriction (ComplexPoint Y.over) st E
          ∑ j ∈ sIdx, ∑ r ∈ (c j).support,
            ((c j).coeff r : ℂ) •
              finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
                (fun _ => δ) (fun _ => True) (by intro _; simp)
                (stage.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
                (Function.update gam (Fin.last (n + 1))
                  (lamSt ^ (eLam + 1 + r) * ESt ^ (i j + 1) * gam (Fin.last (n + 1))))
                (fun idx => if idx.val = n + 1 then q + k j else 0) = 0) →
      ∀ (q : ℕ) (xs : List H), xs.length = n + 1 → ∀ (b : H),
        ∑ j ∈ sIdx, c j * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0 := by
  exact correlator_contact_relation_of_last_stage Y δ (n+1) sIdx k i c eLam

end HodgeAtoms
