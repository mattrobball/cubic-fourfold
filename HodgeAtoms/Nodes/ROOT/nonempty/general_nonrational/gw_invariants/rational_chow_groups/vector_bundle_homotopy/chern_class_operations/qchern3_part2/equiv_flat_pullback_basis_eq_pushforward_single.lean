module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_inverse_image_component_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_single_eq_single

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Basis-cycle case of `flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence`:
for an integral closed substack `V` of `Y`, the flat pullback basis cycle of
`V` along the fibrewise equivalence `e` (reindexed along `m + 0 = m`) is the
proper pushforward along the inverse equivalence `ē` of the basis cycle
`[V]`. This is a missing lemma for
`flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence`; see its
node. On `[V]` both sides are the single reduced component that is the
unique inverse-image component of `V` along `e`, equivalently the reduced
image of `V` under `ē`, with generic length one and coarse-degree /
stabilizer ratio one. -/
@[blueprint "equiv_flat_pullback_basis_eq_pushforward_single"]
theorem flatPullbackBasisCycle_eq_cyclePushforward_single_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (heDim : IsPureRelativeDimensionDMStacks e.left 0)
    (ē : StackOver.Hom Y X) (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor))
    (hēProper : IsProperMorphismDMStacks hY hX ē)
    (m : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m) :
    cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
        (show m + ((0 : ℕ) : ℤ) = m by simp))
      (flatPullbackBasisCycle hX hY e heFlat 0 heDim m V hV hm
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim m V hV hm)) =
      (cyclePushforward hY hX ē hēProper m) (Finsupp.single ⟨V, hV, hm⟩ 1) := by
  classical
  obtain ⟨Z, hZdim, hZcomp, huniq, r, hrProper, hriso, hrdense⟩ :=
    exists_unique_inverseImageComponent_of_isEquivalence hX hY e heEquiv ē hēEquiv
      hcomp hēProper m V hV hm
  have hpush : cyclePushforward hY hX ē hēProper m (Finsupp.single ⟨V, hV, hm⟩ 1) =
      Finsupp.single ⟨Z, hZdim, hm⟩ 1 :=
    cyclePushforward_single_eq_single_of_isEquivalence hX hY e heEquiv heProper ē
      hēEquiv hcomp hēProper m V hV hm Z hZdim r hrProper hriso hrdense
  haveI := inverse_image_components_finite hX hY e heFlat V
  haveI : Fintype {Z' : IntegralClosedSubstack X // IsInverseImageComponent e V Z'} :=
    Fintype.ofFinite _
  have hbasis : flatPullbackBasisCycle hX hY e heFlat 0 heDim m V hV hm
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim m V hV hm) =
      Finsupp.single ⟨Z, flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim
        m V hV hm Z hZcomp, by omega⟩ 1 := by
    rw [flatPullbackBasisCycle_apply hX hY e heFlat 0 heDim m V hV hm
      (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim m V hV hm)]
    rw [Finset.sum_eq_single ⟨Z, hZcomp⟩]
    · have hchoose : Classical.choose (inverse_image_length_exists hX hY e V Z hZcomp) = 1 :=
        inverse_image_length_unique e V Z
          (Classical.choose_spec (inverse_image_length_exists hX hY e V Z hZcomp))
          (hasFlatPullbackLength_one_of_isEquivalence hX hY e heEquiv ē hēEquiv hcomp
            V Z hZcomp)
      rw [hchoose]
    · intro b _ hb
      exfalso
      exact hb (Subtype.ext (huniq b.1 b.2))
    · intro habs
      simp at habs
  have hval : ∀ {a b : ℤ} (h : a = b)
      (i : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
      (cast (congrArg (fun d : ℤ => {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) h) i).1 = i.1 := by
    intro a b h i
    cases h
    rfl
  have hkey : ∀ {a b : ℤ} (h : a = b)
      (i : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}) (c : ℚ),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h)
          (Finsupp.single i c) =
        Finsupp.single (cast (congrArg (fun d : ℤ => {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) h) i) c := by
    intro a b h i c
    cases h
    rfl
  have hcast : cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
        (show m + ((0 : ℕ) : ℤ) = m by simp))
      (flatPullbackBasisCycle hX hY e heFlat 0 heDim m V hV hm
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim m V hV hm)) =
      Finsupp.single ⟨Z, hZdim, hm⟩ 1 := by
    rw [hbasis, hkey (show m + ((0 : ℕ) : ℤ) = m by simp)]
    congr 1
    apply Subtype.ext
    exact hval (show m + ((0 : ℕ) : ℤ) = m by simp) _
  rw [hcast]
  exact hpush.symm

end HodgeAtoms.Stack
