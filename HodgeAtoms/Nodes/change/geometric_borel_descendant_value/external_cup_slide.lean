module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

/-! # Sliding a pulled-back degree-two class across an external cup product -/

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

private theorem list_ofFn_prod_update_central {M : Type*} [Monoid M] {n : ℕ}
    (c : M) (hc : ∀ z : M, z * c = c * z) (f : Fin n → M) (i : Fin n) :
    (List.ofFn (Function.update f i (c * f i))).prod = c * (List.ofFn f).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ ?_ i
    · have htail : (fun k : Fin n =>
          Function.update f 0 (c * f 0) k.succ) = fun k => f k.succ := by
        funext k
        exact Function.update_of_ne (Fin.succ_ne_zero k) _ f
      rw [Function.update_self, htail, mul_assoc]
    · intro i'
      have hhead : Function.update f i'.succ (c * f i'.succ) 0 = f 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i').symm _ f
      have htail : (fun k : Fin n =>
          Function.update f i'.succ (c * f i'.succ) k.succ) =
          Function.update (fun k : Fin n => f k.succ) i' (c * f i'.succ) := by
        funext k
        by_cases hk : k = i'
        · subst hk; simp
        · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne hk),
            Function.update_of_ne hk]
      rw [hhead, htail, ih (fun k => f k.succ) i', ← mul_assoc, hc (f 0), mul_assoc]

/-- If `g i ≫ h = g j ≫ h` and `u` is a cohomology class of degree `2` on `W`, then
multiplying the `i`-th insertion by `h^* u` gives the same external cup product as
multiplying the `j`-th insertion by `h^* u`. -/
theorem externalCupProduct_slide_of_pullback_eq
    {X Z W : TopCat.{0}} (n : ℕ)
    (g : Fin n → (X ⟶ Z)) (h : Z ⟶ W)
    (i j : Fin n) (hij : i ≠ j)
    (hgh : g i ≫ h = g j ≫ h)
    (u : OrdinaryCohomologyRing W ℂ)
    (hu : ∀ q, q ≠ 2 → u q = 0)
    (ins : Fin n → OrdinaryCohomologyRing Z ℂ)
    (x y : OrdinaryCohomologyRing Z ℂ) :
    externalCupProduct ℂ n g
        (Function.update (Function.update ins i (ordinaryCohomologyPullback ℂ h.hom u * x)) j y) =
      externalCupProduct ℂ n g
        (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℂ h.hom u * y)) := by
  classical
  have hu_of : u = DirectSum.of (fun d : ℕ =>
      (W.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) 2 (u 2) := by
    refine DFinsupp.ext fun q => ?_
    by_cases hq : q = 2
    · subst hq
      exact (DirectSum.of_eq_same (β := fun d : ℕ =>
        (W.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) 2 (u 2)).symm
    · exact (hu q hq).trans (DirectSum.of_eq_of_ne (β := fun d : ℕ =>
        (W.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) 2 q (u 2) hq).symm
  have pull_comp : ∀ (k : Fin n) (a : OrdinaryCohomologyRing W ℂ),
      ordinaryCohomologyPullback ℂ (g k).hom (ordinaryCohomologyPullback ℂ h.hom a) =
        ordinaryCohomologyPullback ℂ (g k ≫ h).hom a := by
    intro k a
    have hlin : (ordinaryCohomologyPullback ℂ (g k ≫ h).hom).toLinearMap =
        (ordinaryCohomologyPullback ℂ (g k).hom).toLinearMap.comp
          (ordinaryCohomologyPullback ℂ h.hom).toLinearMap := by
      rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap,
        ordinaryCohomologyPullback_toLinearMap]
      let H (T : TopCat.{0}) (r : ℕ) : Type :=
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r
      let pull {A B : TopCat.{0}} (φ : A ⟶ B) (r : ℕ) : H B r →ₗ[ℂ] H A r :=
        (TopCat.singularCohomologyMap φ r).hom
      have degreewise : pull (g k ≫ h) = fun r => (pull (g k) r).comp (pull h r) := by
        funext r
        exact congrArg ModuleCat.Hom.hom (TopCat.singularCohomologyMap_comp (g k) h r)
      exact (congrArg (fun m => DirectSum.lmap m) degreewise).trans
        (DirectSum.lmap_comp (pull h) (pull (g k)))
    exact (LinearMap.congr_fun hlin a).symm
  let c : OrdinaryCohomologyRing X ℂ := ordinaryCohomologyPullback ℂ (g i ≫ h).hom u
  have hc_of : c = DirectSum.of (fun d : ℕ =>
      (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) 2
      ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2)) := by
    let FW : ℕ → Type := fun d =>
      (W.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
    let FX : ℕ → Type := fun d =>
      (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
    have h1 : ordinaryCohomologyPullback ℂ (g i ≫ h).hom u =
        ordinaryCohomologyPullback ℂ (g i ≫ h).hom (DirectSum.lof ℂ ℕ FW 2 (u 2)) :=
      congrArg (ordinaryCohomologyPullback ℂ (g i ≫ h).hom)
        (hu_of.trans (DirectSum.lof_eq_of ℂ ℕ FW 2 (u 2)).symm)
    exact h1.trans ((HodgeAtoms.Stack.ordinaryCohomologyPullback_lof ℂ (g i ≫ h) 2 (u 2)).trans
      (DirectSum.lof_eq_of ℂ ℕ FX 2 ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2))))
  have hc_comm : ∀ z : OrdinaryCohomologyRing X ℂ, z * c = c * z := by
    intro z
    rw [hc_of]
    exact ordinaryCohomologyRing_commute_of_even X (by decide : Even 2)
      ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2)) z
  let base : Fin n → OrdinaryCohomologyRing X ℂ := fun k =>
    ordinaryCohomologyPullback ℂ (g k).hom (Function.update (Function.update ins i x) j y k)
  have hlhs : (fun k => ordinaryCohomologyPullback ℂ (g k).hom
      (Function.update (Function.update ins i (ordinaryCohomologyPullback ℂ h.hom u * x)) j y k)) =
      Function.update base i (c * base i) := by
    funext k
    by_cases hkj : k = j
    · rw [hkj, Function.update_self, Function.update_of_ne hij.symm]
      dsimp only [base]
      rw [Function.update_self]
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · rw [hki, Function.update_self, Function.update_self, map_mul, pull_comp i u]
        dsimp only [base]
        rw [Function.update_of_ne hij, Function.update_self]
      · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        dsimp only [base]
        rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hrhs : (fun k => ordinaryCohomologyPullback ℂ (g k).hom
      (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℂ h.hom u * y) k)) =
      Function.update base j (c * base j) := by
    funext k
    by_cases hkj : k = j
    · rw [hkj, Function.update_self, Function.update_self, map_mul, pull_comp j u, ← hgh]
      dsimp only [base]
      rw [Function.update_self]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
      dsimp only [base]
      rw [Function.update_of_ne hkj]
  simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  change (List.ofFn (fun k => ordinaryCohomologyPullback ℂ (g k).hom
      (Function.update (Function.update ins i (ordinaryCohomologyPullback ℂ h.hom u * x)) j y k))).prod =
    (List.ofFn (fun k => ordinaryCohomologyPullback ℂ (g k).hom
      (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℂ h.hom u * y) k))).prod
  rw [hlhs, hrhs, list_ofFn_prod_update_central c hc_comm base i,
    list_ofFn_prod_update_central c hc_comm base j]

end HodgeAtoms
