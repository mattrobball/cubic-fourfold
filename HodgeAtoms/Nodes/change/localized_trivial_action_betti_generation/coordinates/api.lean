module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable (K : Type) [Field K] (n : ℕ)
local notation "St" => StackOver (Spec (CommRingCat.of K))

def projProductIter_coordinate : (r : ℕ) → (X : St) → Fin r →
    StackOver.Hom (projProductIter K (List.replicate r n) X) (projStack K n)
  | 0, _ => Fin.elim0
  | r + 1, X =>
    let Y := projProductIter K (List.replicate r n) X
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
    Fin.cons p fun i : Fin r =>
      show P.toOver ⟶ (projStack K n).toOver from q ≫ projProductIter_coordinate r X i

theorem projProductIter_coordinates_induction (X : St)
    (M : ∀ r : ℕ, ∀ Y : St, StackOver.Hom Y X →
      (Fin r → StackOver.Hom Y (projStack K n)) → Prop)
    (base : M 0 X (𝟙 X.toOver) Fin.elim0)
    (step : ∀ (r : ℕ) (Y : St) (f : StackOver.Hom Y X)
      (c : Fin r → StackOver.Hom Y (projStack K n)), IsSeparatedDMFiniteType Y → M r Y f c →
      let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
      let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
      let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
      M (r+1) P (show P.toOver ⟶ X.toOver from q ≫ f) (Fin.cons p fun i : Fin r =>
        show P.toOver ⟶ (projStack K n).toOver from q ≫ c i))
    (hX : IsSeparatedDMFiniteType X) (r : ℕ) :
    M r (projProductIter K (List.replicate r n) X)
      (projProductIter_proj K (List.replicate r n) X) (projProductIter_coordinate K n r X) := by
  induction r with
  | zero => exact base
  | succ r ih => exact step r _ _ _ (projProductIter_dm K _ X hX) ih

theorem projProductIter_proj_flat_pure (X : St) (hX : IsSeparatedDMFiniteType X) (r : ℕ) :
    let f := projProductIter_proj K (List.replicate r n) X
    IsFlatMorphismDMStacks f.left ∧ IsPureRelativeDimensionDMStacks f.left (r*n) := by
  refine projProductIter_coordinates_induction K n X (fun k _ f _ =>
    IsFlatMorphismDMStacks f.left ∧ IsPureRelativeDimensionDMStacks f.left (k*n)) ?_ ?_ hX r
  · rw [Nat.zero_mul]
    exact (equiv_isProper_flat_pureDimensionZero hX hX (𝟙 X.toOver) (by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]; intro T; exact Functor.isEquivalence_refl)).2
  · intro k Y f c hY ih P p q
    have hP := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
      (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
    have hq := projProductPr_flat_pureL K n Y hY
    obtain ⟨hflat, hdim, -⟩ := rationalChowFlatPullback_comp hP hY hX q f hq.1 ih.1 n (k*n)
      hq.2 ih.2 0
    rw [Nat.succ_mul]
    exact ⟨hflat, hdim⟩

end HodgeAtoms.Stack
