module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.FiberedCategory.OfPresheafRestriction
public import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElements
public import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
public import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.BasePullback
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.BasePullbackEquivalence
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.TwoFibreProductOverRestrict

/-!
# The category of elements of a restricted presheaf as a base pullback

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep_iso`:
the category of elements of the restriction `K.op ⋙ G'` of a presheaf of sets `G'` along a
functor `K` is equivalent over the source category to the base pullback along `K` of the category
of elements of `G'`. The functor is `PresheafOfCategories.restrictionComparison` packaged with
its over-field; it is fully faithful because a morphism of a category of elements of a presheaf
of sets is determined by its base, and essentially surjective by transporting the section named
by an object over `K.obj W` along the equality of its base with `K.obj W`.
-/

public section

open CategoryTheory Opposite

attribute [local implicit_reducible] CategoryTheory.Functor.toPseudofunctor'

namespace HodgeAtoms.Stack

universe u

/-- The category of elements of a presheaf of sets restricted along `K` is equivalent over the
source to the base pullback along `K` of the category of elements of the presheaf. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep_iso_elements_pullback"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso_elementsPullback
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
    (K : C ⥤ D) (G' : Dᵒᵖ ⥤ Type u) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection (K.op ⋙ G'))
      (Stacks.CategoryTheory.BasedCategory.basePullback K
        (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ CategoryTheory.typeToCat))).p) := by
  set Φ : (Stacks.CategoryTheory.presheafOfCategories ((K.op ⋙ G') ⋙ CategoryTheory.typeToCat)).obj ⥤
        Stacks.CategoryTheory.BasedCategory.BasePullbackObj K
          (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ CategoryTheory.typeToCat)) := {
    obj := fun X => ⟨X.base, ⟨K.obj X.base, X.fiber⟩, rfl⟩
    map := fun {X Y} f => ⟨f.base, ⟨K.map f.base, f.fiber⟩,
      CategoryTheory.IsHomLift.of_fac' _ _ _ rfl rfl (by
        show K.map f.base = eqToHom rfl ≫ K.map f.base ≫ eqToHom rfl
        simp)⟩
    map_id := fun X => Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext rfl
      (Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext _ _
        (by change K.map (𝟙 X.base) = 𝟙 (K.obj X.base); exact K.map_id X.base))
    map_comp := fun {X Y Z} f g => Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
      rfl
      (Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext _ _
        (by change K.map (f.base ≫ g.base) = K.map f.base ≫ K.map g.base
            exact K.map_comp f.base g.base))
  } with hΦdef
  have hΦbase : ∀ {X Y} (f : X ⟶ Y), (Φ.map f).base = f.base := fun f => rfl
  have hΦover : Φ ⋙ (Stacks.CategoryTheory.BasedCategory.basePullback K
        (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ CategoryTheory.typeToCat))).p =
      Stacks.CategoryTheory.PresheafOfCategories.discreteProjection (K.op ⋙ G') := by
    refine CategoryTheory.Functor.hext (fun X => rfl) (fun X Y f => ?_)
    exact heq_of_eq (by
      change (Φ.map f).base =
        (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection (K.op ⋙ G')).map f
      rw [hΦbase, Stacks.CategoryTheory.PresheafOfCategories.discreteProjection_map])
  have hΦfaith : Φ.Faithful := ⟨fun {X Y f g} h =>
    Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext f g
      ((hΦbase f).symm.trans ((congrArg
        Stacks.CategoryTheory.BasedCategory.BasePullbackObj.Hom.base h).trans (hΦbase g)))⟩
  have hΦfull : Φ.Full := by
    refine ⟨fun {X Y} v => ?_⟩
    have hbase : v.hom.base = K.map v.base := by
      rw [← Stacks.CategoryTheory.PresheafOfCategories.discreteProjection_map]
      exact (@CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _
        (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ CategoryTheory.typeToCat)).p
        _ _ _ v.hom v.isHomLift).symm
    refine ⟨⟨v.base, v.hom.fiber ≫ eqToHom (congrArg
      (fun b : K.obj X.base ⟶ K.obj Y.base =>
        ((G' ⋙ CategoryTheory.typeToCat).toPseudofunctor'.map
          b.op.toLoc).toFunctor.obj (Φ.obj Y).obj.fiber) hbase)⟩, ?_⟩
    refine Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext rfl ?_
    show (Φ.map ⟨v.base, v.hom.fiber ≫ eqToHom (congrArg
      (fun b : K.obj X.base ⟶ K.obj Y.base =>
        ((G' ⋙ CategoryTheory.typeToCat).toPseudofunctor'.map
          b.op.toLoc).toFunctor.obj (Φ.obj Y).obj.fiber) hbase)⟩).hom =
        v.hom
    refine Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext _ _ ?_
    show K.map v.base = v.hom.base
    exact hbase.symm
  have hΦess : Φ.EssSurj := by
    refine ⟨fun Ybp => ?_⟩
    have hz : Ybp.obj.base = K.obj Ybp.base := Ybp.over
    refine ⟨⟨Ybp.base, Discrete.mk (G'.map (eqToHom hz.symm).op Ybp.obj.fiber.as)⟩, ⟨?_⟩⟩
    refine Stacks.CategoryTheory.BasedCategory.basePullbackVerticalIso K (Φ.obj
      ⟨Ybp.base, Discrete.mk (G'.map (eqToHom hz.symm).op Ybp.obj.fiber.as)⟩)
      (z := Ybp.obj) hz ?_ ?_
    · exact Stacks.CategoryTheory.PresheafOfCategories.elementsIsoOfBaseIso
        (eqToIso hz.symm) rfl
    · refine CategoryTheory.IsHomLift.of_fac' _ _ _ rfl hz ?_
      show eqToHom hz.symm = eqToHom rfl ≫ 𝟙 (K.obj Ybp.base) ≫ eqToHom hz.symm
      simp
  haveI := hΦfaith
  haveI := hΦfull
  haveI := hΦess
  exact Stacks.StacksRepresentableCFG.nonempty_equivalenceOver_of_isEquivalence
    (Stacks.CategoryTheory.PresheafOfCategories.isFiberedInSetoids_discreteProjection _).isFiberedInGroupoids
    (Stacks.CategoryTheory.BasedCategory.isFiberedInGroupoids_basePullback K _
      (Stacks.CategoryTheory.PresheafOfCategories.isFiberedInSetoids_discreteProjection
        G').isFiberedInGroupoids)
    Φ hΦover Functor.IsEquivalence.mk

end HodgeAtoms.Stack
