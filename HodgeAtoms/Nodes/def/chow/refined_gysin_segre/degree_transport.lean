module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The cast of a class along an equality of degrees is its transport along that equality. -/
theorem cast_eq_rationalChowReindex {X : StackInGroupoids.{u}} {m n : ℤ} (h : m = n)
    (x : rationalChowGroup X m) :
    cast (congrArg (rationalChowGroup X) h) x = rationalChowReindex h x := by
  subst h
  exact (rationalChowReindex_rfl x).symm

/-- The iterated first Chern operation commutes with transport along an equality of degrees. -/
theorem firstChernChowOperationIter_reindex {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : ℕ) {m k : ℤ} (h : m = k) (h' : m - (e : ℤ) = k - (e : ℤ)) (x : rationalChowGroup Y.X m) :
    firstChernChowOperationIter Y hY L e k (rationalChowReindex h x) =
      rationalChowReindex h' (firstChernChowOperationIter Y hY L e m x) := by
  subst h
  exact (congrArg _ (rationalChowReindex_rfl x)).trans (rationalChowReindex_rfl _).symm

/-- The identity map of a separated finite-type Deligne--Mumford stack is flat of pure relative
dimension zero, and flat pullback along it is the identity. -/
theorem rationalChowFlatPullback_id {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X) :
    ∃ (hf : IsFlatMorphismDMStacks (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left)
      (hd : IsPureRelativeDimensionDMStacks (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left 0),
      ∀ (k : ℤ) (x : rationalChowGroup X.X k),
        rationalChowReindex (Int.add_zero k)
          (rationalChowFlatPullback hX hX (𝟙 (StackOver.toOver X)) hf 0 hd k x) = x := by
  have heq : (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left.IsFiberwiseEquiv :=
    StackInGroupoids.Hom.isFiberwiseEquiv_id X.X
  obtain ⟨-, hf, hd⟩ := equiv_isProper_flat_pureDimensionZero hX hX (𝟙 (StackOver.toOver X)) heq
  refine ⟨hf, hd, fun k x => ?_⟩
  have h := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hX hX
    (𝟙 (StackOver.toOver X)) ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 heq)
    (dmStackProperIdentity X hX) hf hd k x
  have hid := LinearMap.congr_fun (chowProperPushforward_id K k hX).2 x
  exact (congrArg (fun y => rationalChowReindex (Int.add_zero k)
    (rationalChowFlatPullback hX hX (𝟙 (StackOver.toOver X)) hf 0 hd k y)) hid).symm.trans h

end HodgeAtoms.Stack
