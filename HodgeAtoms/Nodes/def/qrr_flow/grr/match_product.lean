module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

theorem qrrFlatProperChern {X S P : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hS : IsSeparatedDMFiniteType S)
    (hP : IsSeparatedDMFiniteType P)
    (g : StackOver.Hom S X) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hd : IsPureRelativeDimensionDMStacks g.left n)
    (p : StackOver.Hom S P) (hp : IsProperMorphismDMStacks hS hP p)
    (x : StackOver.Hom P X) (h : p.left.vcomp x.left = g.left)
    (E : StackFiniteLocallyFreeModule X.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r)
    (k : ℕ) {a b c : ℤ} (u : a + n = b) (v : a - k + n = c)
    (z : rationalChowGroup X.X a) :
    DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks P hP (stackFiniteLocallyFree_pullback x.left E)
      r (stackFiniteLocallyFree_pullback_rank x.left E r hr) k b
      (chowProperPushforward ℂ b hS hP p hp
        (rationalChowReindex u (rationalChowFlatPullback hS hX g hg n hd a z)))) =
    DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ c hS hP p hp
      (rationalChowReindex v (rationalChowFlatPullback hS hX g hg n hd (a - k)
        (chernOperationsDMStacks X hX E r hr k a z)))) := by
  subst b
  subst c
  let G := stackFiniteLocallyFree_pullback x.left E
  have hG := stackFiniteLocallyFree_pullback_rank x.left E r hr
  have hgE := stackFiniteLocallyFree_pullback_rank g.left E r hr
  let w := rationalChowFlatPullback hS hX g hg n hd a z
  obtain ⟨iso⟩ := qrrFlowGRRBundleComp hS.1 hP.1 hX.1 p.left x.left g.left h E
  have eq := chernOperationsDMStacks_eq_of_toEtale_iso S hS (stackFiniteLocallyFree_pullback p.left G)
    (stackFiniteLocallyFree_pullback g.left E) r (stackFiniteLocallyFree_pullback_rank p.left G r hG)
    hgE iso k _ w
  have e := chernOperationsPart3CProperPushforward (K := ℂ) P hP G r hG (a+n) k S hS p hp w
  have flat := chernOperationsDMStacks_flatPullback X S hX hS g n hg hd E r hr hgE a k z
  have move {i j : ℤ} (q : i = j) (t : rationalChowGroup S.X i) :
      DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ j hS hP p hp
        (cast (congrArg (rationalChowGroup S.X) q) t)) =
      DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ i hS hP p hp t) := by
    subst j
    rfl
  exact (congrArg (DirectSum.lof ℚ ℤ _ _) e.symm).trans
    ((congrArg (fun t => DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hS hP p hp t))
      (eq.trans flat.symm)).trans (move (show a - k + n = a + n - k by omega) _))

theorem qrrProductChernLeft {X B P : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b) (k : ℕ)
    (E : StackFiniteLocallyFreeModule X.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r) :
  DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks P hP
    (stackFiniteLocallyFree_pullback x.left E) r
    (stackFiniteLocallyFree_pullback_rank x.left E r hr) k _
      ((bigJFixed_chow_product hX hB hP x y prod a b).exists.choose α η)) =
    DirectSum.lof ℚ ℤ _ _ ((bigJFixed_chow_product hX hB hP x y prod (a-k) b).exists.choose
        (chernOperationsDMStacks X hX E r hr k a α) η) := by
  let F := (bigJFixed_chow_product hX hB hP x y prod a b).exists
  let G := (bigJFixed_chow_product hX hB hP x y prod (a-k) b).exists
  let c := chernOperationsDMStacks P hP (stackFiniteLocallyFree_pullback x.left E)
    r (stackFiniteLocallyFree_pullback_rank x.left E r hr) k (a+b)
  let d := chernOperationsDMStacks X hX E r hr k a
  suffices eq : (DirectSum.lof ℚ ℤ _ _).comp (c.comp (F.choose α)) =
      (DirectSum.lof ℚ ℤ _ _).comp (G.choose (d α)) from LinearMap.congr_fun eq η
  apply rationalChowGroup_linearMap_ext hB b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hB J.1 b J.2]
  obtain ⟨_, _, hS, hs, hg, hd, _⟩ :=
    bigJFixed_product_generator hB hP y x (isTwoCartesian_swap prod) J.1 b J.2
  have e := LinearMap.congr_fun (F.choose_spec.2 J.1 J.2 hS hs hg hd) α
  have e' := LinearMap.congr_fun (G.choose_spec.2 J.1 J.2 hS hs hg hd) (d α)
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at e e' ⊢
  rw [e, e']
  let p := StackOver.twoFibreProductFst y (J.1.W.inclusionOver B)
  let S := StackOver.twoFibreProduct y (J.1.W.inclusionOver B)
  let g : StackOver.Hom S X := show S.toOver ⟶ X.toOver from p ≫ x
  exact qrrFlatProperChern hX hS hP g hg _ hd p hs x rfl E r hr k
    (by have := J.2.2; omega) (by have := J.2.2; omega) α

theorem qrrProductChernRight {X B P : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b) (k : ℕ)
    (E : StackFiniteLocallyFreeModule B.X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r) :
  DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks P hP
    (stackFiniteLocallyFree_pullback y.left E) r
    (stackFiniteLocallyFree_pullback_rank y.left E r hr) k _
      ((bigJFixed_chow_product hX hB hP x y prod a b).exists.choose α η)) =
    DirectSum.lof ℚ ℤ _ _ ((bigJFixed_chow_product hX hB hP x y prod a (b-k)).exists.choose
        α (chernOperationsDMStacks B hB E r hr k b η)) := by
  have swap (i j : ℤ) (z : rationalChowGroup X.X i) (t : rationalChowGroup B.X j) :
      DirectSum.lof ℚ ℤ _ _ ((bigJFixed_chow_product hX hB hP x y prod i j).exists.choose z t) =
      DirectSum.lof ℚ ℤ _ _ ((bigJFixed_chow_product hB hX hP y x
        (isTwoCartesian_swap prod) j i).exists.choose t z) := by
    rw [← bigJFixed_product_swap hX hB hP x y prod i j z t, lof_rationalChowReindex]
  let C := chernOperationTotal P hP (stackFiniteLocallyFree_pullback y.left E) r
    (stackFiniteLocallyFree_pullback_rank y.left E r hr) k
  have e := congrArg C (swap a b α η)
  unfold C at e
  rw [chernOperationTotal_lof, chernOperationTotal_lof] at e
  exact e.trans ((qrrProductChernLeft hB hX hP y x (isTwoCartesian_swap prod) b a η α k E r hr).trans
    (swap _ _ _ _).symm)

end HodgeAtoms
