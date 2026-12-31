module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.c1_push
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Move a line cap along a flat-proper correspondence comparing the two lines
on its middle stack. Both degrees may have been reindexed. -/
@[blueprint "HodgeAtoms.trrFlatProper_cap"]
theorem trrFlatProper_cap {K : Type} [Field K]
    {X S P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hS : IsSeparatedDMFiniteType S)
    (hP : IsSeparatedDMFiniteType P)
    (g : StackOver.Hom S X) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hd : IsPureRelativeDimensionDMStacks g.left n)
    (p : StackOver.Hom S P) (hp : IsProperMorphismDMStacks hS hP p)
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N]
    (e : Nonempty (rationalSectionPullbackTarget p.left hS.1 hP.1 N ≅
      rationalSectionPullbackTarget g.left hS.1 hX.1 L))
    {a b c : ℤ} (u : a + (n : ℤ) = b) (v : a - 1 + (n : ℤ) = c) (w : b - 1 = c)
    (z : rationalChowGroup X.X a) :
    rationalChowReindex w (firstChernChowOperation P hP N b
      (chowProperPushforward K b hS hP p hp
        (rationalChowReindex u (rationalChowFlatPullback hS hX g hg n hd a z)))) =
    chowProperPushforward K c hS hP p hp
      (rationalChowReindex v (rationalChowFlatPullback hS hX g hg n hd (a - 1)
        (firstChernChowOperation X hX L a z))) := by
  subst b
  subst c
  have reidx {i j : ℤ} (q : i = j) (x : rationalChowGroup S.X i) :
      cast (congrArg (rationalChowGroup S.X) q) x = rationalChowReindex q x := by
    subst j
    rfl
  have h := firstChern_push_of_iso hS hP p hp N hN _
    (isInvertible_rationalSectionPullbackTarget g.left hS.1 hX.1 L hL) e (a + (n : ℤ))
    (rationalChowFlatPullback hS hX g hg n hd a z)
  have flat := firstChow_flatPullback hS hX g hg n hd L a z
  have both := h.trans (congrArg (chowProperPushforward K (a + (n : ℤ) - 1) hS hP p hp)
    (flat.trans (reidx w.symm _)))
  refine (congrArg (rationalChowReindex w) both).trans ?_
  rw [rationalChowReindex_properPushforward, rationalChowReindex_trans_apply]

end HodgeAtoms
