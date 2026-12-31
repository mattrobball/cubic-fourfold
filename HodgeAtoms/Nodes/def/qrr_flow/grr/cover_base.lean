module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.cartesian_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- A closed embedding of targets gives a closed immersion of stacks of stable maps in any fixed class. -/
theorem qrrPostcompClosed {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left]
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} {p : StackOver.Hom M(F,n,β) M(A,n,d)}
    (hp : QrrFlowGRRPostcomp j p) : Stack.IsClosedImmersion p.left :=
  isClosedImmersion_of_proper_fullyFaithful hM(A,n,d) hM(F,n,β) p
    (properDMStack_hom_isProper hM(F,n,β) hM(A,n,d)
      (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2 p)
    (fun T => (qrrPostcompFull hp T).1) (fun T => (qrrPostcompFull hp T).2)

/-- Injectivity of flat pullback in each degree implies injectivity on total rational Chow groups. -/
theorem qrrFlowGRRPull_injective {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsFlatMorphismDMStacks f.left) (d : ℕ) (hd : IsPureRelativeDimensionDMStacks f.left d)
    (hinj : ∀ i, Function.Injective (rationalChowFlatPullback hX hY f hf d hd i)) :
    Function.Injective (qrrFlowGRRPull hX hY f hf d hd) := by
  intro x y h
  apply DirectSum.ext_component ℚ
  intro i
  apply hinj i
  have he : (rationalChowFlatPullback hX hY f hf d hd i).comp
      (DirectSum.component ℚ ℤ (fun m => rationalChowGroup Y.X m) i) =
      (DirectSum.component ℚ ℤ (fun m => rationalChowGroup X.X m) (i + (d : ℤ))).comp
        (qrrFlowGRRPull hX hY f hf d hd) := by
    apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, qrrFlowGRRPull_lof]
    by_cases e : k = i
    · subst k
      simp
    · simp [DirectSum.component.of, e]
  exact (LinearMap.congr_fun he x).trans
    ((congrArg (DirectSum.component ℚ ℤ (fun m => rationalChowGroup X.X m) (i + (d : ℤ))) h).trans
      (LinearMap.congr_fun he y).symm)

/-- Restrict a flat scheme approximation to a closed substack. The resulting closed subscheme still detects all rational Chow classes of the substack. -/
theorem qrrCoverBase {M B : StackOver B₀} (hM : IsSeparatedDMFiniteType M)
    (hB : IsSeparatedDMFiniteType B) (g : StackOver.Hom M B) (hg : Stack.IsClosedImmersion g.left)
    {P : Over B₀} (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (q : StackOver.Hom (schemeOverStack P) B) (n : ℕ) (fq : IsFlatMorphismDMStacks q.left)
    (dq : IsPureRelativeDimensionDMStacks q.left n)
    (hD : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
    (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
    (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left n)
    (inj : ∀ i : ℤ, Function.Injective
      (rationalChowFlatPullback hD hM (StackOver.twoFibreProductFst g q) flat n rel i)) :
    ∃ (X : Over B₀) (i : X ⟶ P) (_ : AlgebraicGeometry.IsClosedImmersion i.left)
      (a : StackOver.Hom (schemeOverStack X) M) (hX : IsSeparatedDMFiniteType (schemeOverStack X))
      (fa : IsFlatMorphismDMStacks a.left) (da : IsPureRelativeDimensionDMStacks a.left n),
      IsTwoCartesian a.left (schemeStackMap i.left) g.left q.left ∧
      Function.Injective (qrrFlowGRRPull hX hM a fa n da) := by
  obtain ⟨U, j, hj, t, ht⟩ := qrrClosedSchemeChart g.left hg q.left
  let X : Over B₀ := Over.mk (j ≫ P.hom)
  let i : X ⟶ P := Over.homMk j rfl
  have sq : IsTwoCartesian t (schemeOverStackMap i).left g.left q.left := by
    rw [schemeOverStackMap_left]
    exact ht
  obtain ⟨a, ha⟩ := exists_over_hom g (schemeOverStackMap i) q t (nonempty_iso_of_isTwoCartesian sq)
  have sa : IsTwoCartesian a.left (schemeOverStackMap i).left g.left q.left := ha.symm ▸ sq
  have hX := isSeparatedDM_of_cartesian hM hP hB (a := a) (l := schemeOverStackMap i)
    (r := g) (b := q) sa
  obtain ⟨fa, da⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sa) fq dq
  refine ⟨X, i, hj, a, hX, fa, da, by rw [ha]; exact ht, qrrFlowGRRPull_injective hX hM a fa n da ?_⟩
  intro k
  exact flatPullback_injective_of_equivalent_base_change hD hX hM
    (StackOver.twoFibreProductFst g q) a (StackOver.twoFibreProductSnd g q).left
    (schemeOverStackMap i).left q.left q.left g.left (isTwoCartesian_swap (twoFibreProduct_cartesian g q))
    (isTwoCartesian_swap sa) (Pseudofunctor.StrongTrans.id (schemeOverStack P).X.toSchPseudofunctor)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id _) (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left)
    flat fa n rel da k (inj k)

end HodgeAtoms
