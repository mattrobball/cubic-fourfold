module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension

/-! # Fibre dimension over isomorphic geometric points -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory

/-- Let `t` and `t'` be isomorphic geometric points of `G`.  A point of the fibre of `f` over `t`
has a counterpart in the fibre over `t'`, with the same underlying objects, at which the fibre
has the same dimension. -/
@[blueprint "HodgeAtoms.Stack.exists_fibre_point_of_point_iso"]
theorem exists_fibre_point_of_point_iso
    {F G : SchPseudofunctor.{0}} (f : F.StrongTrans G) {K : Type} [Field K] [IsAlgClosed K]
    {t t' : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans G}
    (e : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory t t')
    (R : SpaceRep f t) (R' : SpaceRep f t')
    (x : R.space.obj (op (Spec (CommRingCat.of K)))) {n : ℕ}
    (h : HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), x⟩) n) :
    ∃ x' : R'.space.obj (op (Spec (CommRingCat.of K))),
      Nonempty ((R'.objOf x').fst ≅ (R.objOf x).fst) ∧
      Nonempty ((R'.objOf x').snd ≅ (R.objOf x).snd) ∧
      HasSpaceDimensionAt R'.space (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), x'⟩) n := by
  let Φ := TauCeti.Stack.twoFiberProduct.lift.{1, 0} f t'
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t) (Iso.refl (C := F ⟶ G) f) ≪≫
      TauCeti.Stack.twoFiberProduct.iso f t ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t) e.symm.symm)
  have hΦ : ∀ b, (Φ.app b).toFunctor.IsEquivalence := fun b =>
    twoFiberProduct_lift_app_isEquivalence_of_iso (Iso.refl (C := F ⟶ G) f) e.symm b
  obtain ⟨θ, hθiso, hθ⟩ := exists_spaceRep_iso_of_fibre_equiv Φ hΦ R R'
  obtain ⟨i⟩ := R'.objOf_pointOf_iso
    ((Φ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (R.objOf x))
  have hx : θ.app (op (Spec (CommRingCat.of K))) x =
      R'.pointOf ((Φ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (R.objOf x)) := hθ _ x
  refine ⟨θ.app (op (Spec (CommRingCat.of K))) x, ?_, ?_, ?_⟩
  · rw [hx]
    exact ⟨(CategoricalPullback.π₁ _ _).mapIso i⟩
  · rw [hx]
    exact ⟨(CategoricalPullback.π₂ _ _).mapIso i⟩
  · have := hθiso
    exact hasSpaceDimensionAt_of_presheaf_iso (asIso θ) x h

end HodgeAtoms.Stack
