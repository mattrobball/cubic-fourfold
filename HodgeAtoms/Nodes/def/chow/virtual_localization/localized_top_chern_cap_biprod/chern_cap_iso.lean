module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Isomorphic finite locally free modules on a separated finite-type DM stack have identical
Chern operations in every degree (proved via Whitney's formula on `0 → A ≅ B → 0 → 0`). -/
theorem chernOperationsDMStacks_eq_of_toEtale_iso {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (A B : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = s)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = s)
    (e : stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B)
    (j : ℕ) (m : ℤ) (g : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY A s rankA j m g =
      chernOperationsDMStacks Y hY B s rankB j m g := by
  let Z0 : StackFiniteLocallyFreeModule Y.X := stackFiniteLocallyFree_zero Y.X
  have rankZ : ∀ x, ∀ t : x.base, (Z0.pullback x).rank t = 0 := fun x t =>
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
      (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
  have hZ0 : Limits.IsZero (stackFiniteLocallyFree_toEtale Z0) := by
    have hcar : (𝟙 Z0.carrier) = 0 := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      have hzsub : Subsingleton (Z0.carrier.val.obj w) := by
        let y := w.unop
        have hzsh : Limits.IsZero ((Z0.pullback y).obj) :=
          stackFiniteLocallyFree_zero_pullback_obj_isZero y
        have hzeval : Limits.IsZero ((SheafOfModules.evaluation
            y.base.ringCatSheaf (op ⊤)).obj (Z0.pullback y).obj) := by
          show Limits.IsZero ((Z0.pullback y).obj.val.obj (op ⊤))
          rw [Limits.IsZero.iff_id_eq_zero] at hzsh ⊢
          have h := congrArg (fun α => α.val.app (op ⊤)) hzsh
          exact h
        haveI : Subsingleton ((SheafOfModules.evaluation
            y.base.ringCatSheaf (op ⊤)).obj (Z0.pullback y).obj) :=
          ModuleCat.subsingleton_of_isZero hzeval
        let e : Z0.carrier.val.obj (op y) ≅ (SheafOfModules.evaluation
            y.base.ringCatSheaf (op ⊤)).obj (Z0.pullback y).obj :=
          (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso (Z0.pullbackIso y) ≪≫
            (SheafOfModules.evaluation y.base.ringCatSheaf (op ⊤)).mapIso
              ((Scheme.Modules.pullbackId y.base).app (Z0.pullback y).obj)
        haveI : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
        exact (ConcreteCategory.bijective_of_isIso e.hom).injective.subsingleton
      haveI := hzsub
      exact Subsingleton.elim s 0
    rw [Limits.IsZero.iff_id_eq_zero, ← stackFiniteLocallyFree_toEtaleMap_id, hcar,
      stackFiniteLocallyFree_toEtaleMap_zero]
  have hZeroEq : (0 : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale Z0) = 0 := rfl
  have hComp : e.hom ≫ (0 : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale Z0) = 0 :=
    Limits.comp_zero
  let sp : (ShortComplex.mk e.hom (0 : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale Z0) hComp).Splitting :=
    { r := e.inv
      s := 0
      f_r := e.hom_inv_id
      s_g := hZ0.eq_of_src _ _
      id := by simp [e.inv_hom_id] }
  have hwhit := ((chernOperations_whitney Y hY).2 A B Z0 s (s + 0) 0 rankA
    (by simpa using rankB) rankZ e.hom 0 hComp sp.shortExact).1 j
  have hZzero : ∀ k : ℕ, 0 < k → chernOperationTotal Y hY Z0 0 rankZ k = 0 := by
    intro k hk
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, chernOperationTotal_lof]
    rw [chernOperationRankBound Y hY Z0 0 rankZ k hk d x]
    simp
  have hZ0_id : chernOperationTotal Y hY Z0 0 rankZ 0 = 1 :=
    chernOperationTotal_zero_dm_stacks Y hY Z0 0 rankZ
  have hEqTot : chernOperationTotal Y hY B s rankB j = chernOperationTotal Y hY A s rankA j := by
    have hsum : chernOperationTotal Y hY B (s + 0) (by simpa using rankB) j =
        chernOperationTotal Y hY A s rankA j * chernOperationTotal Y hY Z0 0 rankZ 0 := by
      rw [hwhit, Finset.sum_eq_single (j, 0)]
      · intro q hq hne
        rw [Finset.mem_antidiagonal] at hq
        have hq2 : 0 < q.2 := by
          rcases q with ⟨q1, q2⟩
          dsimp only at hq
          by_contra h20
          have h20' : q2 = 0 := Nat.eq_zero_of_not_pos (by simpa using h20)
          exact hne (Prod.ext (by omega) h20')
        rw [hZzero q.2 hq2, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero j)) hmem
    rw [hZ0_id, mul_one] at hsum
    exact hsum
  have happ := congrArg (fun T => DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d)
    (m - (j : ℤ)) (T (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m g))) hEqTot.symm
  simp only [chernOperationTotal_lof] at happ
  rw [DirectSum.component.of, DirectSum.component.of] at happ
  simpa using happ

/-- If two constant-rank bundles `A, B` on `[X/T]` have isomorphic pullbacks to every mixed
space (e.g. from `A.carrier ≅ B.carrier`), then their localized equivariant Chern caps agree
in every degree `j`. -/
theorem localizedEquivariantChernCap_eq_of_toEtale_iso {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (A B : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (s : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = s)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = s)
    (hIso : ∀ {Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y
        (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X),
      Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p A) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p B)))
    (j : ℕ) :
    localizedEquivariantChernCap X A j = localizedEquivariantChernCap X B j := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    rw [localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq,
      localizedEquivariantChowCap_tmul, localizedEquivariantChowCap_tmul]
    congr 1
    induction x using DirectSum.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x₁ x₂ h₁ h₂ =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
    | of i g =>
      by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
      · let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
        let d := X.toStackOver.chowDimension
        let c : ℕ := (max (d - i) (d - (i - (j : ℤ))) + 1).toNat
        have hc0 : d - i < (c : ℤ) := by omega
        have hcj : d - (i - (j : ℤ)) < (c : ℤ) := by omega
        let bp : EdidinGrahamStablePair (K := k) r i d := mkStandardStablePair i d c hc0
        let idTest : EquivariantChowTest X := EquivariantChowTest.mk X (𝟙 X.action.action)
        have hspecA := Classical.choose_spec (equivariantChowChernClass_exists X A j)
          idTest i hX bp hcj g
        have hspecB := Classical.choose_spec (equivariantChowChernClass_exists X B j)
          idTest i hX bp hcj g
        have hcap : ∀ (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X),
            equivariantOpCap X ⟨_, equivariantOperationalChowClass_mem_ring X (j : ℤ)
              (equivariantChowChernClass X E j)⟩
              (DirectSum.of (fun m => EquivariantChowGroup X m) i g) =
            (equivariantChowChernClass X E j).val idTest
              (DirectSum.of (fun m => EquivariantChowGroup X m) i g) := fun _ => rfl
        refine (hcap A).trans (Eq.trans ?_ (hcap B).symm)
        rw [equivariantChowChernClass_eq_choose X A j,
          equivariantChowChernClass_eq_choose X B j, ← DirectSum.lof_eq_of ℚ ℤ (fun m => EquivariantChowGroup X m)]
        refine hspecA.trans (Eq.trans ?_ hspecB.symm)
        congr 1
        congr 1
        congr 1
        have hord := (Classical.choose_spec (equivariantChernOperations_compatible (K := k))).1
        let qF := stackActionQuotientForget _ idTest.source.stack idTest.source.action
        let M := bp.mixed qF
        let hM := (X.comparisons i).mixedDM bp
        let p := Pseudofunctor.StrongTrans.vcomp (bp.toQuotient qF).left
          (stackActionQuotientMap _ idTest.source.stack X.stack idTest.source.action
            X.action idTest.hom).left
        let A' := stackFiniteLocallyFree_pullback p A
        let B' := stackFiniteLocallyFree_pullback p B
        have hA' : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (A'.pullback x).rank t = s := fun x t => by
          show ((stackFiniteLocallyFree_pullback p A).pullback x).rank t = s
          exact rankA ((Pseudofunctor.CoGrothendieck.map p).obj x) t
        have hB' : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (B'.pullback x).rank t = s := fun x t => by
          show ((stackFiniteLocallyFree_pullback p B).pullback x).rank t = s
          exact rankB ((Pseudofunctor.CoGrothendieck.map p).obj x) t
        obtain ⟨e⟩ := hIso p
        exact (congrArg (fun T => T (equivariantChowEval X i hX bp g))
          (hord M hM A' j (i + (bp.pair.dimension : ℤ) - (r : ℤ)) s hA')).trans
          ((chernOperationsDMStacks_eq_of_toEtale_iso M hM A' B' s hA' hB' e j
            (i + (bp.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval X i hX bp g)).trans
          (congrArg (fun T => T (equivariantChowEval X i hX bp g))
            (hord M hM B' j (i + (bp.pair.dimension : ℤ) - (r : ℤ)) s hB')).symm)
      · have hγ0 : g = 0 := by
          haveI := equivariantChowGroup_subsingleton X i hX
          exact Subsingleton.elim g 0
        have hz : DirectSum.lof ℚ ℤ (fun m => EquivariantChowGroup X m) i
            (0 : EquivariantChowGroup X i) = 0 := map_zero _
        rw [hγ0, ← DirectSum.lof_eq_of ℚ ℤ (fun m => EquivariantChowGroup X m), hz]
        exact (map_zero _).trans (map_zero _).symm
  | add y w hy hw => simp only [map_add, hy, hw]

end HodgeAtoms.Stack
