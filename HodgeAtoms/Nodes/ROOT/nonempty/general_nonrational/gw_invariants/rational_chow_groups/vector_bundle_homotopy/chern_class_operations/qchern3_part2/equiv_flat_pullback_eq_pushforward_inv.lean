module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_basis_eq_pushforward_single

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The flat pullback along a fibrewise equivalence `e : X ⟶ Y` of separated
finite-type Deligne-Mumford stacks over a field, flat of pure relative dimension
zero, is the proper pushforward along an inverse equivalence `ē : Y ⟶ X`: on a
basis cycle `[V]` the inverse-image components of `V` along `e` are exactly the
reduced image of `V` under `ē`, with generic length one and coarse degree one.
This is a missing lemma for
`cyclePushforward_comp_flatPullback_of_isEquivalence`; see its node. -/
@[blueprint "equiv_flat_pullback_eq_pushforward_inv"]
theorem flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence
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
    (m : ℤ) (β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m) :
    cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
        (show m + ((0 : ℕ) : ℤ) = m by simp))
      ((flatPullbackCycleMap hX hY e heFlat 0 heDim
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m) β) =
      (cyclePushforward hY hX ē hēProper m) β := by
  classical
  have hφ : (LinearEquiv.cast (R := ℚ)
        (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
        (show m + ((0 : ℕ) : ℤ) = m by simp)).toLinearMap.comp
        (flatPullbackCycleMap hX hY e heFlat 0 heDim
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m) =
      cyclePushforward hY hX ē hēProper m := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    obtain ⟨V, hV, hm⟩ := w
    have hsingle : (flatPullbackCycleMap hX hY e heFlat 0 heDim
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m)
        (Finsupp.single ⟨V, hV, hm⟩ 1) =
        flatPullbackBasisCycle hX hY e heFlat 0 heDim m V hV hm
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim m V hV hm) := by
      have happ := flatPullbackCycleMap_apply hX hY e heFlat 0 heDim
        (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m
        (Finsupp.single ⟨V, hV, hm⟩ 1)
      simpa using happ
    show (LinearEquiv.cast (R := ℚ)
        (M := fun d : ℤ => rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
        (show m + ((0 : ℕ) : ℤ) = m by simp)).toLinearMap.comp
        (flatPullbackCycleMap hX hY e heFlat 0 heDim
          (flat_pullback_dimension_over_field K hX hY e heFlat 0 heDim) m)
        (Finsupp.single ⟨V, hV, hm⟩ 1) =
      cyclePushforward hY hX ē hēProper m (Finsupp.single ⟨V, hV, hm⟩ 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.cast_apply,
      hsingle]
    exact flatPullbackBasisCycle_eq_cyclePushforward_single_of_isEquivalence
      hX hY e heEquiv heProper heFlat heDim ē hēEquiv hcomp hēProper m V hV hm
  have hβ := LinearMap.congr_fun hφ β
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.cast_apply] using hβ

end HodgeAtoms.Stack
