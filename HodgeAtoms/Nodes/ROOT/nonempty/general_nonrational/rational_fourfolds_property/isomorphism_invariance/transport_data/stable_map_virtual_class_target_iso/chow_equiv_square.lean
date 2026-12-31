module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along fibrewise equivalences commutes with proper pushforward
for any square with a specified isomorphism between its composites. -/
theorem chowPullback_pushforward_equiv_square
    {K : Type u} [Field K] {X Y X' Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hX' : IsSeparatedDMFiniteType X') (hY' : IsSeparatedDMFiniteType Y')
    (j : StackOver.Hom X Y) (j' : StackOver.Hom X' Y')
    (r : StackOver.Hom X' X) (g : StackOver.Hom Y' Y)
    (e : (r.left ≫ j.left : X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      j'.left ≫ g.left)
    (hj : IsProperMorphismDMStacks hX hY j) (hj' : IsProperMorphismDMStacks hX' hY' j')
    (hr : r.left.IsFiberwiseEquiv) (hg : g.left.IsFiberwiseEquiv)
    (fr : IsFlatMorphismDMStacks r.left) (dr : IsPureRelativeDimensionDMStacks r.left 0)
    (fg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left 0)
    (k : ℤ) (α : rationalChowGroup X.X k) :
    rationalChowReindex (X := Y'.X) (Int.add_zero k)
        (rationalChowFlatPullback hY' hY g fg 0 dg k (chowProperPushforward K k hX hY j hj α)) =
      chowProperPushforward K k hX' hY' j' hj'
        (rationalChowReindex (X := X'.X) (Int.add_zero k)
          (rationalChowFlatPullback hX' hX r fr 0 dr k α)) := by
  have pr := (equiv_isProper_flat_pureDimensionZero hX' hX r hr).1
  have pg := (equiv_isProper_flat_pureDimensionZero hY' hY g hg).1
  obtain ⟨β, rfl⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hX' hX r hr k).2 α
  have hh := (chowProperPushforward_comp K k hX' hX hY r j pr hj).2.symm.trans
    (chowProperPushforward_comp_eq_of_iso hX' hY' hY j' g
      (show X'.toOver ⟶ Y.toOver from r ≫ j) hj' pg
      (dmStackProperComposition hX' hX hY r j pr hj) ⟨e.symm⟩ k)
  have hb := LinearMap.congr_fun hh β
  simp only [LinearMap.comp_apply] at hb
  rw [hb, rationalChowFlatPullback_comp_pushforward_of_isEquivalence hY' hY g
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hg) pg fg dg,
    rationalChowFlatPullback_comp_pushforward_of_isEquivalence hX' hX r
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hr) pr fr dr]

end HodgeAtoms.Stack
