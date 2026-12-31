module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.chow_pushforward_range_of_field_points_mem

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A proper pushforward supported on a closed immersion factors on Chow groups
through that immersion. Only field-valued lifts are needed. -/
theorem chowProperPushforward_range_of_closedImmersion
    {k : Type u} [Field k] {X Y Z : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Z) (g : StackOver.Hom Y Z)
    (hf : IsProperMorphismDMStacks hX hZ f) (hg : IsProperMorphismDMStacks hY hZ g)
    (hc : IsClosedImmersion g.left)
    (hl : ∀ a : StackFieldPoint X.X.toSchPseudofunctor,
      ∃ y, Nonempty (((g.left.app ⟨op a.S⟩).toFunctor.obj y) ≅
        (f.left.app ⟨op a.S⟩).toFunctor.obj a.x))
    (d : ℤ) (z : rationalChowGroup X.X d) :
    ∃ w, chowProperPushforward k d hY hZ g hg w =
      chowProperPushforward k d hX hZ f hf z := by
  obtain ⟨S, e, he, hcomp, hmem⟩ := closedSubstack_of_stackClosedImmersion g hc
  have hS := isSeparatedDMFiniteType_closedSubstack Z hZ S
  obtain ⟨v, hv⟩ := HodgeAtoms.chowProperPushforward_range_of_fieldPoints_mem
    hX hZ f hf S hS (fun a => (hmem a.S _).mpr (hl a)) d z
  obtain ⟨w, hw⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hY hS e he d).2 v
  refine ⟨w, ?_⟩
  rw [chowProperPushforward_of_comp_eq hY hS hZ d e (S.inclusionOver Z) g hcomp
    (equiv_isProper_flat_pureDimensionZero hY hS e he).1
    (closedSubstack_inclusionOver_isProper hZ S hS) hg w, hw]
  exact hv

end HodgeAtoms.Stack
