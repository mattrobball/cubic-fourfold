module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
public import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_top_chern_cap_biprod.transport
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_eval.api
public import HodgeAtoms.Nodes.def.chow.localized_equivariant_chern_cap.api
public import HodgeAtoms.Nodes.def.chow.localized_equivariant_chow_cap.api
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.chern_commute

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

set_option quotPrecheck false

local notation "Tgrp" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The localized equivariant Chern cap operators of any two constant-rank bundles commute. -/
theorem commute_localizedEquivariantChernCap {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (E E' : StackFiniteLocallyFreeModule (stackActionQuotient (Tgrp k r) X.stack X.action).X)
    {rE rE' : ℕ}
    (hE : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (E.pullback x).rank t = rE)
    (hE' : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (E'.pullback x).rank t = rE')
    (j l : ℕ) :
    Commute (localizedEquivariantChernCap X E j)
      (localizedEquivariantChernCap X E' l) := by
  classical
  let cOp : StackFiniteLocallyFreeModule (stackActionQuotient (Tgrp k r) X.stack X.action).X →
      ℕ → equivariantOperationalChowRing X :=
    fun F m => ⟨(equivariantChowChernClass X F m).val,
      equivariantOperationalChowClass_mem_ring X (m : ℤ) (equivariantChowChernClass X F m)⟩
  let opA := equivariantOpCap X (cOp E j)
  let opB := equivariantOpCap X (cOp E' l)
  have hop : Commute opA opB := by
    rw [Commute]
    apply LinearMap.ext
    intro z
    change opA (opB z) = opB (opA z)
    induction z using DirectSum.induction_on with
    | zero =>
      calc
        opA (opB 0) = opA 0 := congrArg opA (map_zero opB)
        _ = 0 := map_zero opA
        _ = opB 0 := (map_zero opB).symm
        _ = opB (opA 0) := congrArg opB (map_zero opA).symm
    | add z₁ z₂ ih₁ ih₂ =>
      calc
        opA (opB (z₁ + z₂)) = opA (opB z₁ + opB z₂) := congrArg opA (map_add opB z₁ z₂)
        _ = opA (opB z₁) + opA (opB z₂) := map_add opA (opB z₁) (opB z₂)
        _ = opB (opA z₁) + opB (opA z₂) := by rw [ih₁, ih₂]
        _ = opB (opA z₁ + opA z₂) := (map_add opB (opA z₁) (opA z₂)).symm
        _ = opB (opA (z₁ + z₂)) := congrArg opB (map_add opA z₁ z₂).symm
    | of i y =>
      by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
      · let d := X.toStackOver.chowDimension
        let c : ℕ := (max (max (max (d - i) (d - (i - (j : ℤ))))
          (d - (i - (l : ℤ)))) (d - ((i - (l : ℤ)) - (j : ℤ))) + 1).toNat
        have hci : d - i < (c : ℤ) := by omega
        have hcij : d - (i - (j : ℤ)) < (c : ℤ) := by omega
        have hcil : d - (i - (l : ℤ)) < (c : ℤ) := by omega
        have hcilj : d - ((i - (l : ℤ)) - (j : ℤ)) < (c : ℤ) := by omega
        have hcijl : d - ((i - (j : ℤ)) - (l : ℤ)) < (c : ℤ) := by omega
        let b : EdidinGrahamStablePair (K := k) r i d := mkStandardStablePair i d c hci
        let bj : EdidinGrahamStablePair (K := k) r (i - (j : ℤ)) d :=
          ⟨c, by simpa using hcij, b.pair, b.classifying, b.classifies⟩
        let bl : EdidinGrahamStablePair (K := k) r (i - (l : ℤ)) d :=
          ⟨c, by simpa using hcil, b.pair, b.classifying, b.classifies⟩
        let bjl : EdidinGrahamStablePair (K := k) r ((i - (j : ℤ)) - (l : ℤ)) d :=
          ⟨c, by simpa using hcijl, b.pair, b.classifying, b.classifies⟩
        let blj : EdidinGrahamStablePair (K := k) r ((i - (l : ℤ)) - (j : ℤ)) d :=
          ⟨c, by simpa using hcilj, b.pair, b.classifying, b.classifies⟩
        let qforget := stackActionQuotientForget (Tgrp k r) X.stack X.action
        let M := b.mixed qforget
        let hM : IsSeparatedDMFiniteType M := (X.comparisons i).mixedDM b
        let Et := stackFiniteLocallyFree_pullback (b.toQuotient qforget).left E
        let Et' := stackFiniteLocallyFree_pullback (b.toQuotient qforget).left E'
        have hrEt : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (Et.pullback x).rank t = rE := fun x t =>
          stackFiniteLocallyFree_pullback_rank (b.toQuotient qforget).left E rE hE x t
        have hrEt' : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (Et'.pullback x).rank t = rE' := fun x t =>
          stackFiniteLocallyFree_pullback_rank (b.toQuotient qforget).left E' rE' hE' x t
        let m : ℤ := i + (b.pair.dimension : ℤ) - (r : ℤ)
        let w := equivariantChowEval X i hX b y
        have hdegR0 : m - (j : ℤ) = (i - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by
          dsimp only [m]; omega
        have hdegL0 : m - (l : ℤ) = (i - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by
          dsimp only [m]; omega
        have hdegR1 : (i - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) - (l : ℤ) =
            ((i - (j : ℤ)) - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by omega
        have hdegL1 : (i - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
            ((i - (l : ℤ)) - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by omega
        -- Right-hand side of the commutation: E then E'.
        let wR1 : rationalChowGroup M.X ((i - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) :=
          rationalChowReindex (X := M.X) hdegR0
            (chernOperationsDMStacks M hM Et rE hrEt j m w)
        let zR1 : EquivariantChowGroup X (i - (j : ℤ)) :=
          (equivariantChowEval X (i - (j : ℤ)) hX bj).symm wR1
        have hR1 : equivariantOpCap X (cOp E j) (inc[X, i] y) =
            inc[X, i - (j : ℤ)] zR1 :=
          equivariantOpCap_chernClass_lof_gen X E rE j hE i hX b hcij hM hrEt
            (by omega) y
        have hzR1 : equivariantChowEval X (i - (j : ℤ)) hX bj zR1 = wR1 := by
          simp only [zR1]
          exact LinearEquiv.apply_symm_apply _ _
        let wR2 : rationalChowGroup M.X
            (((i - (j : ℤ)) - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) :=
          rationalChowReindex (X := M.X) hdegR1
            (chernOperationsDMStacks M hM Et' rE' hrEt' l
              ((i - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) wR1)
        let zR2 : EquivariantChowGroup X ((i - (j : ℤ)) - (l : ℤ)) :=
          (equivariantChowEval X ((i - (j : ℤ)) - (l : ℤ)) hX bjl).symm wR2
        have hR2 : equivariantOpCap X (cOp E' l) (equivariantOpCap X (cOp E j) (inc[X, i] y)) =
            inc[X, (i - (j : ℤ)) - (l : ℤ)] zR2 := by
          rw [hR1]
          have hstep := equivariantOpCap_chernClass_lof_gen X E' rE' l hE' (i - (j : ℤ)) hX bj
            hcijl hM hrEt' hdegR1 zR1
          rw [hzR1] at hstep
          exact hstep
        -- Left-hand side of the commutation: E' then E.
        let wL1 : rationalChowGroup M.X ((i - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) :=
          rationalChowReindex (X := M.X) hdegL0
            (chernOperationsDMStacks M hM Et' rE' hrEt' l m w)
        let zL1 : EquivariantChowGroup X (i - (l : ℤ)) :=
          (equivariantChowEval X (i - (l : ℤ)) hX bl).symm wL1
        have hL1 : equivariantOpCap X (cOp E' l) (inc[X, i] y) =
            inc[X, i - (l : ℤ)] zL1 :=
          equivariantOpCap_chernClass_lof_gen X E' rE' l hE' i hX b hcil hM hrEt'
            (by omega) y
        have hzL1 : equivariantChowEval X (i - (l : ℤ)) hX bl zL1 = wL1 := by
          simp only [zL1]
          exact LinearEquiv.apply_symm_apply _ _
        let wL2 : rationalChowGroup M.X
            (((i - (l : ℤ)) - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) :=
          rationalChowReindex (X := M.X) hdegL1
            (chernOperationsDMStacks M hM Et rE hrEt j
              ((i - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) wL1)
        let zL2 : EquivariantChowGroup X ((i - (l : ℤ)) - (j : ℤ)) :=
          (equivariantChowEval X ((i - (l : ℤ)) - (j : ℤ)) hX blj).symm wL2
        have hL2 : equivariantOpCap X (cOp E j) (equivariantOpCap X (cOp E' l) (inc[X, i] y)) =
            inc[X, (i - (l : ℤ)) - (j : ℤ)] zL2 := by
          rw [hL1]
          have hstep := equivariantOpCap_chernClass_lof_gen X E rE j hE (i - (l : ℤ)) hX bl
            hcilj hM hrEt hdegL1 zL1
          rw [hzL1] at hstep
          exact hstep
        -- Rewrite both nested ordinary Chern expressions using ordinary commutation.
        have hripL := chernOperationsDMStacks_rationalChowReindex M hM Et rE hrEt j hdegL0
          (chernOperationsDMStacks M hM Et' rE' hrEt' l m w)
        have hripR := chernOperationsDMStacks_rationalChowReindex M hM Et' rE' hrEt' l hdegR0
          (chernOperationsDMStacks M hM Et rE hrEt j m w)
        have hcomm := chernOperationsDMStacks_commute_apply M hM Et Et' rE rE' hrEt hrEt' j l m w
        have hLmid : m - (l : ℤ) - (j : ℤ) =
            ((i - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) - (j : ℤ) :=
          congrArg (fun t => t - (j : ℤ)) hdegL0
        have hRmid : m - (j : ℤ) - (l : ℤ) =
            ((i - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) - (l : ℤ) :=
          congrArg (fun t => t - (l : ℤ)) hdegR0
        let FN := chernOperationsDMStacks M hM Et rE hrEt j (m - (l : ℤ))
          (chernOperationsDMStacks M hM Et' rE' hrEt' l m w)
        let GN := chernOperationsDMStacks M hM Et' rE' hrEt' l (m - (j : ℤ))
          (chernOperationsDMStacks M hM Et rE hrEt j m w)
        have h_mlj : m - (l : ℤ) - (j : ℤ) = m - (j : ℤ) - (l : ℤ) := by omega
        have hcomm' : rationalChowReindex (X := M.X) h_mlj FN = GN := hcomm
        have hFN : FN = rationalChowReindex (X := M.X) h_mlj.symm GN := by
          have h := congrArg (rationalChowReindex (X := M.X) h_mlj.symm) hcomm'
          rw [rationalChowReindex_trans_apply] at h
          have heq : rationalChowReindex (X := M.X) (h_mlj.trans h_mlj.symm) FN = FN := by
            rw [rationalChowReindex_eq_proof (h_mlj.trans h_mlj.symm) rfl FN,
              rationalChowReindex_rfl]
          rw [heq] at h
          exact h
        let eL : m - (j : ℤ) - (l : ℤ) =
            ((i - (l : ℤ)) - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by omega
        let eR : m - (j : ℤ) - (l : ℤ) =
            ((i - (j : ℤ)) - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) := by omega
        have hwL_expand : wL2 = rationalChowReindex (X := M.X) eL GN := by
          dsimp only [wL2, wL1]
          rw [hripL]
          rw [rationalChowReindex_trans_apply]
          rw [show chernOperationsDMStacks M hM Et rE hrEt j (m - (l : ℤ))
                (chernOperationsDMStacks M hM Et' rE' hrEt' l m w) = FN from rfl]
          rw [hFN]
          rw [rationalChowReindex_trans_apply]
        have hwR_expand : wR2 = rationalChowReindex (X := M.X) eR GN := by
          dsimp only [wR2, wR1]
          rw [hripR]
          rw [rationalChowReindex_trans_apply]
        have eRat : (((i - (j : ℤ)) - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) =
            (((i - (l : ℤ)) - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) := by omega
        have hwL2 : wL2 = rationalChowReindex (X := M.X) eRat wR2 := by
          rw [hwL_expand, hwR_expand, rationalChowReindex_trans_apply]
        have eDeg : ((i - (l : ℤ)) - (j : ℤ)) = ((i - (j : ℤ)) - (l : ℤ)) := by omega
        have eRatChow : rationalChowGroup (bjl.mixed qforget).X
              (((i - (j : ℤ)) - (l : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) =
            rationalChowGroup (blj.mixed qforget).X
              (((i - (l : ℤ)) - (j : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ)) :=
          congrArg (fun t => rationalChowGroup M.X t) eRat
        have hinc := inc_eval_symm_cast_of_codim X hX eDeg blj bjl rfl HEq.rfl HEq.rfl
          eRatChow wR2
        have hinc' : DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v)
              ((i - (j : ℤ)) - (l : ℤ))
              ((equivariantChowEval X ((i - (j : ℤ)) - (l : ℤ)) hX bjl).symm wR2) =
            DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v)
              ((i - (l : ℤ)) - (j : ℤ))
              ((equivariantChowEval X ((i - (l : ℤ)) - (j : ℤ)) hX blj).symm
                (cast eRatChow wR2)) := hinc
        have hLR : inc[X, (i - (l : ℤ)) - (j : ℤ)] zL2 =
            inc[X, (i - (j : ℤ)) - (l : ℤ)] zR2 := by
          dsimp only [zL2, zR2]
          calc
            inc[X, (i - (l : ℤ)) - (j : ℤ)]
                ((equivariantChowEval X ((i - (l : ℤ)) - (j : ℤ)) hX blj).symm wL2)
                = inc[X, (i - (l : ℤ)) - (j : ℤ)]
                    ((equivariantChowEval X ((i - (l : ℤ)) - (j : ℤ)) hX blj).symm
                      (cast eRatChow wR2)) := by
                  congr 1
                  apply congrArg (fun z => (equivariantChowEval X
                    ((i - (l : ℤ)) - (j : ℤ)) hX blj).symm z)
                  rw [cast_eq_rationalChowReindex (X := M.X) eRat wR2]
                  exact hwL2
            _ = inc[X, (i - (j : ℤ)) - (l : ℤ)]
                  ((equivariantChowEval X ((i - (j : ℤ)) - (l : ℤ)) hX bjl).symm wR2) :=
                  hinc'.symm
        exact hL2.trans (hLR.trans hR2.symm)
      · have hsub : Subsingleton (EquivariantChowGroup X i) :=
          equivariantChowGroup_subsingleton X i hX
        have hy : y = 0 := Subsingleton.elim _ _
        subst hy
        simp only [map_zero]
  rw [localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq]
  change Commute (localizedEquivariantChowCap X (cOp E j))
    (localizedEquivariantChowCap X (cOp E' l))
  rw [Commute]
  apply LinearMap.ext
  intro z
  change localizedEquivariantChowCap X (cOp E j)
      (localizedEquivariantChowCap X (cOp E' l) z) =
    localizedEquivariantChowCap X (cOp E' l)
      (localizedEquivariantChowCap X (cOp E j) z)
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
      rw [localizedEquivariantChowCap_tmul, localizedEquivariantChowCap_tmul,
        localizedEquivariantChowCap_tmul, localizedEquivariantChowCap_tmul]
      congr 1
      have hx := congrArg (fun f => f x) hop.eq
      simpa only [mul_apply_eq_comp] using hx
  | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

end HodgeAtoms.Stack
