module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_cover_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.IntegralSubstack
set_option backward.isDefEq.respectTransparency false
local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- Let a finite family of proper flat morphisms of pure relative dimension zero to a separated finite-type Deligne–Mumford stack over the complex numbers have separated finite-type Deligne–Mumford sources. Suppose that after every base change from an integral scheme, the projections are flat of pure relative dimension zero, one is an equivalence, and all others have empty source. Every rational Chow class on the target is the sum of the proper pushforwards of its flat pullbacks. -/
theorem qrrClopenSum {I : Type*} [Fintype I] {Y : StackOver B₀} (hY : IsSeparatedDMFiniteType Y)
    (X : I → StackOver B₀) (hX : ∀ i, IsSeparatedDMFiniteType (X i))
    (p : ∀ i, StackOver.Hom (X i) Y) (hp : ∀ i, IsProperMorphismDMStacks (hX i) hY (p i))
    (hf : ∀ i, IsFlatMorphismDMStacks (p i).left)
    (hd : ∀ i, IsPureRelativeDimensionDMStacks (p i).left 0)
    (partition : ∀ Z : Over B₀, IsIntegral Z.left →
      ∀ u : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y,
      ∃ i, (StackOver.twoFibreProductFst u (p i)).left.IsFiberwiseEquiv ∧
        ∀ j, j ≠ i → IsEmpty (StackPoints (StackOver.twoFibreProduct u (p j)).X))
    (base : ∀ Z : Over B₀, ∀ u : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y, ∀ i,
      IsFlatMorphismDMStacks (StackOver.twoFibreProductFst u (p i)).left ∧
      IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst u (p i)).left 0)
    (k : ℤ) (x : rationalChowGroup Y.X k) :
    x = ∑ i, chowProperPushforward ℂ k (hX i) hY (p i) (hp i)
      (rationalChowReindex (Int.add_zero k)
        (rationalChowFlatPullback (hX i) hY (p i) (hf i) 0 (hd i) k x)) := by
  classical
  let F := fun i => (chowProperPushforward ℂ k (hX i) hY (p i) (hp i)).comp
    ((rationalChowReindex (Int.add_zero k)).comp
      (rationalChowFlatPullback (hX i) hY (p i) (hf i) 0 (hd i) k))
  suffices h : LinearMap.id = ∑ i, F i by
    have h₁ := LinearMap.congr_fun h x
    rw [LinearMap.sum_apply] at h₁
    exact h₁
  apply rationalChowGroup_linearMap_ext hY k
  intro W
  obtain ⟨Z, hZ, hT, _, _, u, hu, _, V, _, hV, a, ha, eq⟩ :=
    segreZero_gen_cover_degree Y hY k W.property.2 W
  apply smul_right_injective _ ha.ne'
  dsimp only
  rw [LinearMap.id_apply, ← map_smul (∑ i, F i), ← eq, LinearMap.sum_apply]
  obtain ⟨i, hi, hrest⟩ := partition Z hZ u
  rw [Finset.sum_eq_single i]
  · obtain ⟨hf', hd'⟩ := base Z u i
    obtain ⟨hP, hs, e⟩ := flatProperBaseChange hT hY (hX i) u hu (p i) (hf i) 0 (hd i) hf' hd' k
    let f := StackOver.twoFibreProductFst u (p i)
    let s := StackOver.twoFibreProductSnd u (p i)
    have hprop := (equiv_isProper_flat_pureDimensionZero hP hT f hi).1
    have c := chowProperPushforward_iso_congr hP hY k _ _
      (dmStackProperComposition hP hT hY f u hprop hu)
      (dmStackProperComposition hP (hX i) hY s (p i) hs (hp i))
      ⟨TauCeti.Stack.twoFiberProduct.iso u.left (p i).left⟩
    rw [(chowProperPushforward_comp ℂ k hP hT hY f u hprop hu).2,
      (chowProperPushforward_comp ℂ k hP (hX i) hY s (p i) hs (hp i)).2] at c
    have e₁ := LinearMap.congr_fun e
    simp only [LinearMap.comp_apply] at e₁
    simp only [F, LinearMap.comp_apply]
    have c₁ := LinearMap.congr_fun c
    simp only [LinearMap.comp_apply] at c₁
    erw [e₁, ← chowProperPushforward_reindex, ← c₁,
      chowProperPushforward_flatPullback_of_equiv hP hT f hi hprop hf' hd']
  · intro j _ hj
    obtain ⟨hf', hd'⟩ := base Z u j
    obtain ⟨hP, hs, e⟩ := flatProperBaseChange hT hY (hX j) u hu (p j) (hf j) 0 (hd j) hf' hd' k
    have := hrest j hj
    have := rationalChowGroup_subsingleton_of_isEmpty (StackOver.twoFibreProduct u (p j)).X (k + (0 : ℕ))
    have e₁ := LinearMap.congr_fun e
    simp only [LinearMap.comp_apply] at e₁
    simp only [F, LinearMap.comp_apply]
    erw [e₁, Subsingleton.elim
      (rationalChowFlatPullback hP hT _ hf' 0 hd' k _) 0, map_zero, map_zero, map_zero]
  · simp
end HodgeAtoms
