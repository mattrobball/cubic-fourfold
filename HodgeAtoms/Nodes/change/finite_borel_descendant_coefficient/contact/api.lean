module

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open scoped TensorProduct
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A singleton coefficient with powers only at the last marking is the pushforward
of the iterated last cotangent cap, expressed at any equal integral dimension r. -/
theorem contact_coefficient_of_last_cap
    {D : Type*} [Zero D] {n a b : ℕ} {Y B : TopCat}
    (d : D) (hs : ¬ (d = 0 ∧ n + 1 < 3))
    (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) a b Y B)
    (L : SheafOfModules.{1} (structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (F.M PUnit.unit).X.toSchPseudofunctor) L]
    (hL : F.psi PUnit.unit (Fin.last n) =
      firstChernChowOperation (F.M PUnit.unit) (F.hM PUnit.unit) L)
    (g : Fin (n + 1) → OrdinaryCohomologyRing Y ℂ) (k : ℕ) (r : ℤ)
    (hr : F.v PUnit.unit + (a : ℤ) - k = r) :
    letI := F.hausdorff
    letI := F.charts
    letI := F.compact
    letI := F.integral
    letI := F.noetherian
    letI := F.projective
    letI := F.finiteType
    let vir := (Equiv.ofBijective _ (F.homotopy PUnit.unit)).symm (F.cone PUnit.unit)
    let y := rationalChowReindex hr (firstChernChowOperationIter (F.M PUnit.unit)
      (F.hM PUnit.unit) L k (F.v PUnit.unit + a) vir)
    let cl := fun t : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup F.P.left (t : ℤ)) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint F.P)) (2 * t) from projectiveCycleClass F.P (t : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ F.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
      (fun _ => d) (fun _ => True) (by intro z; simp) (F.reindex Subtype.val) g
      (fun i => if i.val = n then k else 0) =
    if ht : 0 ≤ r then
      virtualBorelPushforward ℂ b (2 * r.toNat) F.orientation F.p
        (qToCHomology _ _ (cl r.toNat (chowProperPushforward ℂ (r.toNat : ℤ)
          (F.hM PUnit.unit) F.hP (F.ev PUnit.unit) (F.proper PUnit.unit)
          ((Int.toNat_of_nonneg ht).symm ▸ y))))
        (externalCupProduct ℂ (n + 1) F.pr g)
    else 0 := by
  classical
  let := F.hausdorff
  let := F.charts
  let := F.compact
  let := F.integral
  let := F.noetherian
  let := F.projective
  let := F.finiteType
  intro vir y cl
  let p := fun k : ℕ => fun i : Fin (n + 1) => if i.val = n then k else 0
  let M := F.M PUnit.unit
  let hM := F.hM PUnit.unit
  let m := F.v PUnit.unit + (a : ℤ)
  have hc (j : ℕ) : stageCappedCycle F PUnit.unit (p j) =
      ⟨m - j, firstChernChowOperationIter M hM L j m vir⟩ := by
    induction j with
    | zero =>
      have hz : stageCappedCycle F PUnit.unit (p 0) = ⟨m, vir⟩ := by
        unfold stageCappedCycle
        simp [p, m, vir]
      rw [hz, firstChernChowOperationIter_zero M hM L m (by omega)]
      exact Sigma.ext (by dsimp only; omega) (cast_heq _ _).symm
    | succ j ih =>
      unfold p at ih ⊢
      rw [stageCappedCycle_last_succ, ih, firstChernChowOperationIter_succ M hM L j m (by omega)]
      dsimp only
      rw [hL]
      exact Sigma.ext (by dsimp only; omega) (cast_heq _ _).symm
  have hy : stageCappedCycle F PUnit.unit (p k) = ⟨r, y⟩ := by
    rw [hc]
    unfold y
    rw [rationalChowReindex_apply]
    exact Sigma.ext hr (cast_heq _ _).symm
  have hdim (z : ↥(Finset.univ : Finset PUnit.{1})) :
      (stageCappedCycle (F.reindex Subtype.val) z (p k)).1 = r := congrArg Sigma.fst hy
  rw [finiteBorelDescendantCoefficient_eq_sum_cycles _ _ _ _ _ _ _ _ hs (fun _ => r) hdim]
  have hsum : ∀ f : ↥(Finset.univ : Finset PUnit.{1}) →
      DirectSum ℕ (fun j => ↥(Cohomology ℂ B j)),
      (∑ z, f z) = f ⟨PUnit.unit, Finset.mem_univ _⟩ := fun f => by simp
  rw [hsum]
  split
  · rename_i ht
    have hcy : stageEvaluationCycle F PUnit.unit (p k) r.toNat
        ((congrArg Sigma.fst hy).trans (Int.toNat_of_nonneg ht).symm) =
        cl r.toNat (chowProperPushforward ℂ (r.toNat : ℤ) hM F.hP (F.ev PUnit.unit)
          (F.proper PUnit.unit) ((Int.toNat_of_nonneg ht).symm ▸ y)) := by
      unfold stageEvaluationCycle
      have aux (v : Σ t, rationalChowGroup M.X t) (hv : v = ⟨r, y⟩) :
          ((show v.1 = (r.toNat : ℤ) from
            (congrArg Sigma.fst hv).trans (Int.toNat_of_nonneg ht).symm) ▸ v.2 :
              rationalChowGroup M.X (r.toNat : ℤ)) = (Int.toNat_of_nonneg ht).symm ▸ y := by
        subst v
        rfl
      exact congrArg (fun z => cl r.toNat (chowProperPushforward ℂ (r.toNat : ℤ) hM F.hP
        (F.ev PUnit.unit) (F.proper PUnit.unit) z)) (aux _ hy)
    exact congrArg (fun c => virtualBorelPushforward ℂ b (2 * r.toNat) F.orientation F.p
      (qToCHomology _ _ c) (externalCupProduct ℂ (n + 1) F.pr g)) hcy
  · rfl

end HodgeAtoms
