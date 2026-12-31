module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- The chart map induced by an identity morphism acts as identity on lifts. -/
@[blueprint "stack_etale_scheme_point_fiber_map_id"]
theorem geometricPointEtaleFiberMap_id {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (z : geometricPointEtaleFiberValue x V) :
    geometricPointEtaleFiberMap x (𝟙 V) z = z := by
  cases z with
  | mk a b e =>
    cases a
    cases b
    have hη : ∀ q : ULift (Discrete
        ((Spaces.AlgSpace.toPresheaf.obj V.V).obj (op T))),
        (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso (𝟙 V)) ⟨op T⟩)).hom.app q = 𝟙 _ := by
      intro q
      cases q with
      | up q =>
        cases q with
        | mk q =>
          change (EtaleSiteHom.α (𝟙 V) (op T) q).hom = _
          simp [EtaleSiteHom.α]
          rfl
    have hη' : ∀ q : ULift (Discrete
        ((Spaces.AlgSpace.toPresheaf.obj V.V).obj (op T))),
        ((EtaleSiteHom.iso (𝟙 V)).hom.as.app ⟨op T⟩).toNatTrans.app q = 𝟙 _ := by
      intro q
      simpa only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hη q
    simp [geometricPointEtaleFiberMap,
      CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.transform,
      CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
      CategoryTheory.Limits.CategoricalPullback.toCatCommSqOver,
      CategoryTheory.CatCommSq.iso]
    constructor
    · rfl
    · ext
      simp [hη']

theorem geometricPointEtaleFiberMap_snd {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : U ⟶ V)
    (z : geometricPointEtaleFiberValue x U) :
    (geometricPointEtaleFiberMap x f z).snd =
      ULift.up (Discrete.mk ((EtaleSiteHom.φ f).hom.app (op T) z.snd.down.as)) := by
  cases z with
  | mk a b e =>
    cases a
    cases b with
    | up b =>
      cases b with
      | mk q => rfl

theorem geometricPointEtaleFiberMap_iso_hom {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : U ⟶ V)
    (z : geometricPointEtaleFiberValue x U) :
    (geometricPointEtaleFiberMap x f z).iso.hom =
      z.iso.hom ≫ (EtaleSiteHom.α f (op T) z.snd.down.as).hom ≫
        (V.v.app ⟨op T⟩).toFunctor.map
          (eqToHom (geometricPointEtaleFiberMap_snd x f z).symm) := by
  cases z with
  | mk a b e =>
    cases a
    cases b with
    | up b =>
      cases b with
      | mk q =>
        have hη : ((EtaleSiteHom.iso f).hom.as.app ⟨op T⟩).toNatTrans.app
            (ULift.up (Discrete.mk q)) = (EtaleSiteHom.α f (op T) q).hom := by
          change ((EtaleSiteHom.iso f).hom.as.app ⟨op T⟩).toNatTrans.app _ =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso f) ⟨op T⟩)).hom.app _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        simp [geometricPointEtaleFiberMap,
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.transform,
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
          CategoryTheory.Limits.CategoricalPullback.toCatCommSqOver,
          CategoryTheory.CatCommSq.iso]
        exact hη

end HodgeAtoms.Stack
