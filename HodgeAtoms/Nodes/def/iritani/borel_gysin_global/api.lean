module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import all HodgeAtoms.Nodes.def.iritani.borel_gysin_global

public section

open CategoryTheory

namespace HodgeAtoms

/-- Unfolding equation for `borelGlobalRes` on a homogeneous class. -/
theorem borelGlobalRes_of (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (j : ℕ)
    (a : (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) :
    borelGlobalRes Z
        (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) j a) =
      DirectSum.of (fun k : ℕ =>
          ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) j
        (borelStageRes Z j j a) := by
  classical
  unfold borelGlobalRes
  rw [← DirectSum.lof_eq_of ℂ ℕ
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) j a]
  rw [DirectSum.toModule_lof]
  change (DirectSum.lof ℂ ℕ
      (fun k : ℕ =>
        ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) j)
      (borelStageRes Z j j a) =
    (DirectSum.of
      (fun k : ℕ =>
        ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) j)
      (borelStageRes Z j j a)
  rw [DirectSum.lof_eq_of]

/-- Unfolding equation for `borelGlobalDel` on a homogeneous class. -/
theorem borelGlobalDel_of (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (m : ℕ)
    (a : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    borelGlobalDel Z
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) m a) =
      if hm : m = 0 then 0 else
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) (m - 1)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z (m - 1) (m + 1) (by omega))
            (borelStageDel Z (m + 1) (m - 1) (by omega)
              ((gradedCastEquiv
                (fun d : ℕ => (TopCat.of Z).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
                (by omega : m = (m - 1) + 1)).toLinearMap a))) := by
  classical
  unfold borelGlobalDel
  rw [← DirectSum.lof_eq_of ℂ ℕ
    (fun k : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) m a]
  rw [DirectSum.toModule_lof]
  dsimp only
  split_ifs with hm
  · rfl
  · change DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) (m - 1)
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z (m - 1) (m + 1) (by omega))
          (borelStageDel Z (m + 1) (m - 1) (by omega)
            ((gradedCastEquiv
              (fun d : ℕ => (TopCat.of Z).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
              (by omega : m = (m - 1) + 1)).toLinearMap a))) =
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) (m - 1)
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z (m - 1) (m + 1) (by omega))
          (borelStageDel Z (m + 1) (m - 1) (by omega)
            ((gradedCastEquiv
              (fun d : ℕ => (TopCat.of Z).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
              (by omega : m = (m - 1) + 1)).toLinearMap a)))
    rfl

/-- Unfolding equation for `borelGlobalDel` on a class of positive degree `k+1`. -/
theorem borelGlobalDel_of_succ (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (k : ℕ)
    (a : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 1)) :
    borelGlobalDel Z
        (DirectSum.of (fun j : ℕ =>
          ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
          (k + 1) a) =
      DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) k
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (k + 2) (by omega))
          (borelStageDel Z (k + 2) k (by omega) a)) := by
  classical
  have hk1 : k + 1 - 1 = k := by omega
  have hk2 : k + 1 + 1 = k + 2 := by omega
  have hcast_eq :
      (gradedCastEquiv
        (fun d : ℕ => (TopCat.of Z).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
        (by omega : k + 1 = ((k + 1) - 1) + 1)).toLinearMap a = a := by
    unfold gradedCastEquiv
    rfl
  unfold borelGlobalDel
  rw [← DirectSum.lof_eq_of ℂ ℕ
    (fun j : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
    (k + 1) a]
  rw [DirectSum.toModule_lof]
  dsimp only
  rw [dite_eq_right (by omega : ¬ (k + 1 = 0))]
  change DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) k
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (k + 2) (by omega))
        (borelStageDel Z (k + 2) k (by omega)
          ((gradedCastEquiv
            (fun d : ℕ => (TopCat.of Z).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
            (by omega : k + 1 = k + 1)).toLinearMap a))) =
    DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) k
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (k + 2) (by omega))
        (borelStageDel Z (k + 2) k (by omega) a))
  rw [hcast_eq]

end HodgeAtoms
