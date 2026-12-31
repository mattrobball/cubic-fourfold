module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A proper section on objects of a fibrewise equivalence acts on Chow groups
by flat pullback along the equivalence. -/
theorem chowPushforward_eq_pullback_of_section
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y X)
    (hf : IsProperMorphismDMStacks hX hY f) (hg : IsProperMorphismDMStacks hY hX g)
    (he : ∀ S : Scheme.{u}, (g.left.app ⟨op S⟩).toFunctor.IsEquivalence)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 0)
    (hs : ∀ (S : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op S⟩),
      (g.left.app ⟨op S⟩).toFunctor.obj ((f.left.app ⟨op S⟩).toFunctor.obj x) = x)
    (k : ℤ) (α : rationalChowGroup X.X k) :
    chowProperPushforward K k hX hY f hf α =
      rationalChowReindex (X := Y.X) (Int.add_zero k)
        (rationalChowFlatPullback hY hX g flat 0 pure k α) := by
  have hcomp := (chowProperPushforward_comp K k hX hY hX f g hf hg).2
  have hid := (chowProperPushforward_id K k hX).2
  have hfg := chowProperPushforward_eq_of_obj_eq k hX hX
    (show X.toOver ⟶ X.toOver from f ≫ g) (𝟙 X.toOver)
    (dmStackProperComposition hX hY hX f g hf hg) (dmStackProperIdentity X hX) hs
  have hpush : chowProperPushforward K k hY hX g hg
      (chowProperPushforward K k hX hY f hf α) = α :=
    LinearMap.congr_fun (hcomp.symm.trans (hfg.trans hid)) α
  have h := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hY hX g he hg
    flat pure k (chowProperPushforward K k hX hY f hf α)
  rw [hpush] at h
  exact h.symm

end HodgeAtoms.Stack
