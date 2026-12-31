module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along an equivalence identifies Chow groups, their whole
fundamental classes and the first Chern actions of corresponding lines. -/
theorem rationalChowEquiv_preserving_top_and_chern {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (g : StackOver.Hom X Y) (he : g.left.IsFiberwiseEquiv) :
    ∃ E : ∀ d : ℤ, rationalChowGroup Y.X d ≃ₗ[ℚ] rationalChowGroup X.X d,
      (∀ d, E d (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) d) =
        closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) d) ∧
      ∀ (B : StackFiniteLocallyFreeModule Y.X) (BX : StackFiniteLocallyFreeModule X.X)
        [_hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale B)]
        [_hBX : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale BX)],
        Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B) ≅
          stackFiniteLocallyFree_toEtale BX) →
        ∀ (m : ℤ) (x : rationalChowGroup Y.X m),
          firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale BX) m (E m x) =
            E (m - 1) (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale B) m x) := by
  obtain ⟨hp, hf, hd⟩ := equiv_isProper_flat_pureDimensionZero hX hY g he
  let E (d : ℤ) : rationalChowGroup Y.X d ≃ₗ[ℚ] rationalChowGroup X.X d :=
    { toLinearMap := (rationalChowReindex (X := X.X) (Int.add_zero d)).comp
        (rationalChowFlatPullback hX hY g hf 0 hd d)
      invFun := chowProperPushforward K d hX hY g hp
      left_inv := chowProperPushforward_flatPullback_of_equiv hX hY g he hp hf hd d
      right_inv := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
        hX hY g ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he) hp hf hd d }
  have hE (d : ℤ) (x : rationalChowGroup Y.X d) : E d x =
      rationalChowReindex (Int.add_zero d) (rationalChowFlatPullback hX hY g hf 0 hd d x) := rfl
  refine ⟨E, ?_, ?_⟩
  · intro d
    have htop {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B) :
        (ClosedSubstack.top B).inverseImage f = ClosedSubstack.top A := by
      apply closedSubstack_eq_of_pointwise
      intro T x
      rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.top_objects_prop,
        ClosedSubstack.top_objects_prop]
      exact Iff.rfl
    rw [hE, rationalChowFlatPullback_closedSubstackFundamentalChowClass]
    exact (closedSubstackFundamentalChowClass_reindex (X := X) hX
      ((ClosedSubstack.top Y.X).inverseImage g.left) (Int.add_zero d)).trans
        (congrArg (fun W => closedSubstackFundamentalChowClass X hX W d)
          (htop (A := X.X) (B := Y.X) g.left))
  · intro B BX hB hBX iso m x
    rw [hE, hE, firstChernChowOperation_reindex _ _ _ _ (by omega)]
    exact firstChernChowOperation_flatPullback_reindex hX hY g hf 0 hd B BX iso
      (by omega) (Int.add_zero (m - 1)) x

end HodgeAtoms.Stack
