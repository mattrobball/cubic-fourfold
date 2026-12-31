module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum_union
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum_pull
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The direct sum has a scheme complement of the product of the closed loci, with both projections and an additive fibre dimension bound. -/
theorem exists_schemeOpenSum {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    {w₁ n₁ : ℕ} {E₁ : StackFiniteLocallyFreeModule B.X}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w₁ E₁)
    (Z₁ : ClosedSubstack (bundleTotalSpace hB.1 V₁).X)
    (hd₁ : IsFibreDimensionLE (closedBundleMap hB V₁ Z₁) n₁) (U₁ : Over S₀)
    (e₁ : StackOver.Hom (schemeOverStack U₁) (Z₁.openComplement (bundleTotalSpace hB.1 V₁)).1)
    (he₁ : e₁.left.IsFiberwiseEquiv)
    {w₂ n₂ : ℕ} {E₂ : StackFiniteLocallyFreeModule B.X}
    (V₂ : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w₂ E₂)
    (Z₂ : ClosedSubstack (bundleTotalSpace hB.1 V₂).X)
    (hd₂ : IsFibreDimensionLE (closedBundleMap hB V₂ Z₂) n₂) (U₂ : Over S₀)
    (e₂ : StackOver.Hom (schemeOverStack U₂) (Z₂.openComplement (bundleTotalSpace hB.1 V₂)).1)
    (he₂ : e₂.left.IsFiberwiseEquiv) :
    ∃ (E : StackFiniteLocallyFreeModule B.X)
      (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 (w₁ + w₂) E)
      (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X),
      IsFibreDimensionLE (closedBundleMap hB V Z) (n₁ + n₂) ∧
      (∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1),
      e.left.IsFiberwiseEquiv) ∧
      ∃ (p : StackOver.Hom (bundleTotalSpace hB.1 V) (bundleTotalSpace hB.1 V₁))
        (q : StackOver.Hom (bundleTotalSpace hB.1 V) (bundleTotalSpace hB.1 V₂)),
      Cell((bundleTotalSpace hB.1 V),B;p.left.vcomp (bundleProj hB.1 V₁).left,(bundleProj hB.1 V).left) ∧
      Cell((bundleTotalSpace hB.1 V),B;q.left.vcomp (bundleProj hB.1 V₂).left,(bundleProj hB.1 V).left) ∧
      ∀ (T : Scheme.{0}) (x : (bundleTotalSpace hB.1 V).X.toSchPseudofunctor.obj ⟨op T⟩),
      Z.objects.prop ⟨op T⟩ x ↔ Z₁.objects.prop ⟨op T⟩ ((p.left.app ⟨op T⟩).toFunctor.obj x) ∧
        Z₂.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x) := by
  obtain ⟨V, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec B.X hB.1 (w₁ + w₂)
    (stackFiniteLocallyFree_biprod E₁ E₂)
    (stackFiniteLocallyFree_biprod_rank E₁ E₂ w₁ w₂ V₁.rank_eq V₂.rank_eq)
  obtain ⟨p, q, _, hc, _, hp, hq, -⟩ := directSumBundleGeometry B hB.1 E₁ E₂ V₁ V₂ V
  rw [isFibreDimensionLE_iff, closedBundleMap_left] at hd₁ hd₂
  obtain ⟨Z, hd, hz⟩ := schemeOpenSum_closed p q (bundleProj hB.1 V)
    (bundleProj hB.1 V₁) (bundleProj hB.1 V₂) hc hp Z₁ Z₂ (n₁ := n₁) (n₂ := n₂)
    ((isFibreDimensionLE_iff _ _).mpr hd₁) ((isFibreDimensionLE_iff _ _).mpr hd₂)
  refine ⟨_, V, Z, ?_, ?_, p, q, hp, hq, hz⟩
  · rw [isFibreDimensionLE_iff, closedBundleMap_left]
    exact (isFibreDimensionLE_iff _ _).mp hd
  · refine schemeOpenSum_union Z (Z₁.inverseImage p.left) (Z₂.inverseImage q.left) ?_
      (schemeOpenSum_pull hB V₂ p q _ hc Z₁ U₁ e₁ he₁)
      (schemeOpenSum_pull hB V₁ q p _ (isTwoCartesian_swap hc) Z₂ U₂ e₂ he₂)
    intro T x
    rw [Z₁.mem_inverseImage_iff, Z₂.mem_inverseImage_iff]
    exact hz T x

/-- The codimensions of the complements of two scheme parts add up in the sum of the two bundles. -/
theorem HasSchemeOpen.add {B : StackOver S₀} {hB : IsSeparatedDMFiniteType B} {a b : ℕ}
    (h₁ : HasSchemeOpen B hB a) (h₂ : HasSchemeOpen B hB b) : HasSchemeOpen B hB (a + b) := by
  rw [hasSchemeOpen_iff] at h₁ h₂ ⊢
  obtain ⟨w₁, n₁, hw₁, _, V₁, Z₁, hd₁, U₁, e₁, he₁⟩ := h₁
  obtain ⟨w₂, n₂, hw₂, _, V₂, Z₂, hd₂, U₂, e₂, he₂⟩ := h₂
  obtain ⟨E, V, Z, hd, hs, -⟩ := exists_schemeOpenSum hB V₁ Z₁ hd₁ U₁ e₁ he₁ V₂ Z₂ hd₂ U₂ e₂ he₂
  exact ⟨w₁ + w₂, n₁ + n₂, by omega, E, V, Z, hd, hs⟩

theorem HasSchemeOpen.mono {B : StackOver S₀} {hB : IsSeparatedDMFiniteType B} {a b : ℕ}
    (h : HasSchemeOpen B hB b) (hab : a ≤ b) : HasSchemeOpen B hB a := by
  rw [hasSchemeOpen_iff] at h ⊢
  obtain ⟨w, n, hn, r⟩ := h
  exact ⟨w, n, by omega, r⟩

theorem HasSchemeOpen.all {B : StackOver S₀} {hB : IsSeparatedDMFiniteType B} (h : HasSchemeOpen B hB 1) (a : ℕ) :
    HasSchemeOpen B hB a := by
  induction a with
  | zero => exact h.mono (by omega)
  | succ a ih => exact ih.add h

end HodgeAtoms.Stack
