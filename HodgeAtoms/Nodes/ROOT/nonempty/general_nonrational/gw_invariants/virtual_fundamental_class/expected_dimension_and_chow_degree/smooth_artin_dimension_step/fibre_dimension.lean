module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.composite_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_dimension_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_comparison

/-! # Fibre dimension of an atlas pulled back along a representable map -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `a : h_U ⟶ Z` be representable, `f : Y ⟶ Z`, and `p : h_V ⟶ Y ×_Z h_U` representable and
étale. The fibre of `h_V ⟶ Y` over a point `y` of `Y` over an algebraically closed field has the
same dimension as the fibre of `a` over `f y`, at corresponding points. -/
theorem hasSpaceDimensionAt_fibre_of_etale {Y Z : StackInGroupoids.{u}} {U V : Scheme.{u}}
    {P : BaseHomProperty.{u}}
    (f : StackInGroupoids.Hom Y Z) (a : StackInGroupoids.Hom (schemeStack U) Z)
    (ha : IsRepresentableWith P a)
    (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f a))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    {K : Type u} [Field K] [IsAlgClosed K]
    (y : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) Y)
    (Q : SpaceRep (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)) y)
    (R : SpaceRep a (y.vcomp f))
    (d : CategoricalPullback
      ((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)).app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (c : CategoricalPullback (f.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (hc : (p.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj d.fst = c)
    (j : c.fst ≅ (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj d.snd)
    (hj : HEq d.iso j)
    (ξ : R.space.obj (op (Spec (CommRingCat.of K))))
    (hξ : Nonempty (R.objOf ξ ≅ ⟨c.snd, d.snd,
      c.iso.symm ≪≫ (f.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso j⟩))
    {b : ℕ} (hb : HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩) b) :
    HasSpaceDimensionAt Q.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), Q.pointOf d⟩) b := by
  classical
  obtain ⟨R₁, -⟩ := (twoFibreProductFst_isRepresentableWith f a ha).2.2 _ y
  obtain ⟨θ₁, hθ₁, hét⟩ := exists_compositeSpaceMap_of_representable p
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) y hp Q R₁
  obtain ⟨Φ, hΦ, hΦobj⟩ := exists_fibre_comparison f a y
  obtain ⟨θ₂, hθ₂iso, hθ₂⟩ := exists_spaceRep_iso_of_fibre_equiv Φ hΦ R₁ R
  have hpt : (θ₁ ≫ θ₂).app (op (Spec (CommRingCat.of K))) (Q.pointOf d) = ξ := by
    change θ₂.app (op (Spec (CommRingCat.of K)))
      (θ₁.app (op (Spec (CommRingCat.of K))) (Q.pointOf d)) = ξ
    rw [hθ₂, hθ₁, ← R.pointOf_objOf ξ]
    apply (R.pointOf_eq_iff).2
    obtain ⟨e₁⟩ := Q.objOf_pointOf_iso d
    obtain ⟨e₂⟩ := R₁.objOf_pointOf_iso ((compFibreToBase p
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) y
      (op (Spec (CommRingCat.of K)))).obj (Q.objOf (Q.pointOf d)))
    obtain ⟨e₃⟩ := hξ
    subst hc
    obtain rfl := eq_of_heq hj
    obtain ⟨e₄⟩ := hΦobj ⟨op (Spec (CommRingCat.of K))⟩
      ((p.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj d.fst) d.snd d.iso
    exact ⟨(Φ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso
      (e₂ ≪≫ (compFibreToBase p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) y
        (op (Spec (CommRingCat.of K)))).mapIso e₁) ≪≫ e₄ ≪≫ e₃.symm⟩
  refine hasSpaceDimensionAt_of_etale_map R.isAlgebraicSpace (θ₁ ≫ θ₂) (fun S z => ?_)
    (Q.pointOf d) (hpt.symm ▸ hb)
  obtain ⟨W, k, q, hpb, hq⟩ := hét S (z ≫ inv θ₂)
  refine ⟨W, k, q, ?_, hq⟩
  exact IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso θ₂)
    (by simp) (by simp) (by simp) (by simp)

end HodgeAtoms.Stack
