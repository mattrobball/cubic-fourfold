module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- If `g i ≫ h = g j ≫ h` for continuous maps of spaces and `u` is a rational cohomology
class of degree `2` on `W`, then multiplying the `i`-th insertion by `h^* u` gives the same
rational external cup product as multiplying the `j`-th insertion by `h^* u`. -/
theorem externalCupProduct_slide_of_pullback_eq_rat
    {X Z W : TopCat.{0}} (n : ℕ)
    (g : Fin n → (X ⟶ Z)) (h : Z ⟶ W)
    (i j : Fin n) (hij : i ≠ j)
    (hgh : g i ≫ h = g j ≫ h)
    (u : OrdinaryCohomologyRing W ℚ)
    (hu : ∀ q, q ≠ 2 → u q = 0)
    (ins : Fin n → OrdinaryCohomologyRing Z ℚ)
    (x y : OrdinaryCohomologyRing Z ℚ) :
    externalCupProduct ℚ n g
        (Function.update (Function.update ins i (ordinaryCohomologyPullback ℚ h.hom u * x)) j y) =
      externalCupProduct ℚ n g
        (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℚ h.hom u * y)) := by
  classical
  have mul_of : ∀ (F : Type) [TopologicalSpace F] {p q n : ℕ} (hn : p + q = n)
      (a : (TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (b : (TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      ((DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) d : Type)) p a *
        DirectSum.of _ q b : OrdinaryCohomologyRing F ℚ)) =
        DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) d : Type)) n
          ((TopCat.of F).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom p q n hn a b) := by
    intro F _ p q n hn a b
    subst hn
    exact (singularCohomologyCupAlgebra (TopCat.of F) ℚ).1 p q a b
  have commute_even : ∀ (F : Type) [TopologicalSpace F] {q : ℕ} (hq : Even q)
      (b : (TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)
      (x : OrdinaryCohomologyRing F ℚ),
      Commute x (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) q b) := by
    intro F _ q hq b x
    induction x using DirectSum.induction_on with
    | zero => exact Commute.zero_left _
    | add x y hx hy => exact hx.add_left hy
    | of p a =>
      have hcomm := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℚ)
        (TopCat.of F) ℚ (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
        (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
          Category.comp_id]) (p := p) (q := q) (n := p + q) rfl a b
      rw [(hq.mul_left p).neg_one_pow, one_zsmul] at hcomm
      exact (mul_of F rfl a b).trans
        ((congrArg (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) (p + q)) hcomm.symm).trans
          (mul_of F (Nat.add_comm q p) b a).symm)
  have list_ofFn_prod_update_central : ∀ {M : Type} [Monoid M] {n : ℕ}
      (c : M), (∀ z : M, z * c = c * z) → ∀ (f : Fin n → M) (i : Fin n),
      (List.ofFn (Function.update f i (c * f i))).prod = c * (List.ofFn f).prod := by
    intro M _ n c hc f i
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
  have hu_of : u = DirectSum.of (fun d : ℕ =>
      (W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) 2 (u 2) := by
    refine DFinsupp.ext fun q => ?_
    by_cases hq : q = 2
    · subst hq
      exact (DirectSum.of_eq_same (β := fun d : ℕ =>
        (W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) 2 (u 2)).symm
    · exact (hu q hq).trans (DirectSum.of_eq_of_ne (β := fun d : ℕ =>
        (W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) 2 q (u 2) hq).symm
  have pull_comp : ∀ (k : Fin n) (a : OrdinaryCohomologyRing W ℚ),
      ordinaryCohomologyPullback ℚ (g k).hom (ordinaryCohomologyPullback ℚ h.hom a) =
        ordinaryCohomologyPullback ℚ (g k ≫ h).hom a := by
    intro k a
    have hlin : (ordinaryCohomologyPullback ℚ (g k ≫ h).hom).toLinearMap =
        (ordinaryCohomologyPullback ℚ (g k).hom).toLinearMap.comp
          (ordinaryCohomologyPullback ℚ h.hom).toLinearMap := by
      rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap,
        ordinaryCohomologyPullback_toLinearMap]
      let H (T : TopCat.{0}) (r : ℕ) : Type :=
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r
      let pull {A B : TopCat.{0}} (φ : A ⟶ B) (r : ℕ) : H B r →ₗ[ℚ] H A r :=
        (TopCat.singularCohomologyMap φ r).hom
      have degreewise : pull (g k ≫ h) = fun r => (pull (g k) r).comp (pull h r) := by
        funext r
        exact congrArg ModuleCat.Hom.hom (TopCat.singularCohomologyMap_comp (g k) h r)
      exact (congrArg (fun m => DirectSum.lmap m) degreewise).trans
        (DirectSum.lmap_comp (pull h) (pull (g k)))
    exact (LinearMap.congr_fun hlin a).symm
  let c : OrdinaryCohomologyRing X ℚ := ordinaryCohomologyPullback ℚ (g i ≫ h).hom u
  have hc_of : c = DirectSum.of (fun d : ℕ =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)) 2
      ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2)) := by
    let FW : ℕ → Type := fun d =>
      (W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)
    let FX : ℕ → Type := fun d =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d : Type)
    have h1 : ordinaryCohomologyPullback ℚ (g i ≫ h).hom u =
        ordinaryCohomologyPullback ℚ (g i ≫ h).hom (DirectSum.lof ℚ ℕ FW 2 (u 2)) :=
      congrArg (ordinaryCohomologyPullback ℚ (g i ≫ h).hom)
        (hu_of.trans (DirectSum.lof_eq_of ℚ ℕ FW 2 (u 2)).symm)
    exact h1.trans ((HodgeAtoms.Stack.ordinaryCohomologyPullback_lof ℚ (g i ≫ h) 2 (u 2)).trans
      (DirectSum.lof_eq_of ℚ ℕ FX 2 ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2))))
  have hc_comm : ∀ z : OrdinaryCohomologyRing X ℚ, z * c = c * z := by
    intro z
    rw [hc_of]
    exact commute_even X (by decide : Even 2)
      ((TopCat.singularCohomologyMap (g i ≫ h) 2).hom (u 2)) z
  let base : Fin n → OrdinaryCohomologyRing X ℚ := fun k =>
    ordinaryCohomologyPullback ℚ (g k).hom (Function.update (Function.update ins i x) j y k)
  have hlhs : (fun k => ordinaryCohomologyPullback ℚ (g k).hom
      (Function.update (Function.update ins i (ordinaryCohomologyPullback ℚ h.hom u * x)) j y k)) =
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
  have hrhs : (fun k => ordinaryCohomologyPullback ℚ (g k).hom
      (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℚ h.hom u * y) k)) =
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
  change (List.ofFn (fun k => ordinaryCohomologyPullback ℚ (g k).hom
      (Function.update (Function.update ins i (ordinaryCohomologyPullback ℚ h.hom u * x)) j y k))).prod =
    (List.ofFn (fun k => ordinaryCohomologyPullback ℚ (g k).hom
      (Function.update (Function.update ins i x) j (ordinaryCohomologyPullback ℚ h.hom u * y) k))).prod
  rw [hlhs, hrhs]
  calc
    (List.ofFn (Function.update base i (c * base i))).prod
        = c * (List.ofFn base).prod :=
          list_ofFn_prod_update_central (M := OrdinaryCohomologyRing ↥X ℚ) (n := n)
            c hc_comm base i
    _ = (List.ofFn (Function.update base j (c * base j))).prod :=
          (list_ofFn_prod_update_central (M := OrdinaryCohomologyRing ↥X ℚ) (n := n)
            c hc_comm base j).symm

end HodgeAtoms
