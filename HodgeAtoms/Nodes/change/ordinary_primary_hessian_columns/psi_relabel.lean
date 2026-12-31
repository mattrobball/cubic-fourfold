module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
public import HodgeAtoms.Nodes.«def».qrr_flow.supersymmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.foldl_conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.foldl_perm

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

/-- Relabelling transports the full psi product on the virtual class when the
marked cotangent modules pull back to the corresponding relabelled modules. -/
theorem descendantPsiCapClass_relabel_of_iso
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (σ : Equiv.Perm (Fin n))
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hRelabel : ∀ (S : Scheme.{0})
        (x : (stableMapDMRealization F n β).X.toSchPseudofunctor.obj ⟨op S⟩),
      (r.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling F n β σ x)
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r)
    (hIso : ∀ i : Fin n, Nonempty (rationalSectionPullbackTarget r.left
        (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1
        (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
          (chosenStableMapMarkedCotangentPresentation F n β
            (stableMapDMRealization_dm F n β).1) i) ≅
      stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β
          (stableMapDMRealization_dm F n β).1) (σ i)))
    (b : Fin n → ℕ) (k : ℤ) :
    chowProperPushforward ℂ k (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r hrProper (descendantPsiCapClass F n β b k) =
      descendantPsiCapClass F n β (b ∘ σ) k := by
  let A := fun m : ℤ => rationalChowGroup (stableMapDMRealization F n β).X m
  let push (m : ℤ) : A m → A m := chowProperPushforward ℂ m
    (stableMapDMRealization_dm F n β) (stableMapDMRealization_dm F n β) r hrProper
  let R (x : ∀ m, A m) := fun m => push m (x m)
  let c (i : Fin n) (x : ∀ m, A m) := stableMapPsiPowerStep F n β i x
  let v := fun m => virtualFundamentalClass F n β m
  have hv : R v = v := funext (relabelEquivarianceVirtualClass F n β σ r hRelabel
    (stableMapDMRealization_dm F n β) hrProper)
  have hcast {u w : ℤ} (e : u = w) (x : A u) :
      push w (cast (congrArg A e) x) = cast (congrArg A e) (push u x) := by
    cases e
    rfl
  have step (i : Fin n) (x : ∀ m, A m) : c i (R x) = R (c (σ i) x) := by
    funext m
    change stableMapPsiPowerStep F n β i (R x) m =
      push m (stableMapPsiPowerStep F n β (σ i) x m)
    rw [stableMapPsiPowerStep_apply, stableMapPsiPowerStep_apply, hcast (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)]
    exact congrArg (cast (congrArg A (show m + 1 - ((1 : ℕ) : ℤ) = m by omega)))
      (stableMapPsiPower_relabel_pushforward_of_iso F n β σ i 1 (m + 1)
        r hrProper (hIso i) (x (m + 1))).symm
  have conj (i : Fin n) (x : ∀ m, A m) : c (σ.symm i) (R x) = R (c i x) := by
    simpa only [Equiv.apply_symm_apply] using step (σ.symm i) x
  let l := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  have perm := foldl_apply_perm_of_commuting c (stableMapPsiPowerStep_comm F n β)
    (markings_perm_map_symm b σ) v
  have eq := perm.trans ((foldl_apply_map c σ.symm l v).trans
    (foldl_apply_of_conj_of_fixed (fun i => c (σ.symm i)) c R conj l v hv))
  rw [descendantPsiCapClass_eq_fold, descendantPsiCapClass_eq_fold]
  exact congrFun eq.symm k

end HodgeAtoms
