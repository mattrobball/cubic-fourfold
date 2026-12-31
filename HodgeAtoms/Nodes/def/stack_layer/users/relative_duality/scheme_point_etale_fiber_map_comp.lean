module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

/-- The chart action for a composite is the composite of the chart actions. -/
@[blueprint "stack_etale_scheme_point_fiber_map_comp"]
theorem geometricPointEtaleFiberMap_comp {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    {U V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (f : U ⟶ V) (g : V ⟶ W) (z : geometricPointEtaleFiberValue x U) :
    geometricPointEtaleFiberMap x (f ≫ g) z =
      geometricPointEtaleFiberMap x g (geometricPointEtaleFiberMap x f z) := by
  cases z with
  | mk a b e =>
    cases a
    cases b
    have hη : ∀ q : ULift (Discrete (U.V.obj.obj (op T))),
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso (f ≫ g)) ⟨op T⟩)).hom.app q =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso f) ⟨op T⟩)).hom.app q) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso g) ⟨op T⟩)).hom.app
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ f).hom.app (op T) q.down.as)))) := by
      intro q
      cases q with
      | up q =>
        cases q with
        | mk q0 =>
          change (EtaleSiteHom.α (f ≫ g) (op T) q0).hom =
            (EtaleSiteHom.α f (op T) q0).hom ≫
              (EtaleSiteHom.α g (op T) ((EtaleSiteHom.φ f).hom.app (op T) q0)).hom
          erw [etaleSiteHom_α_comp]
          rfl
    have hη' : ∀ q : ULift (Discrete (U.V.obj.obj (op T))),
        ((EtaleSiteHom.iso (f ≫ g)).hom.as.app ⟨op T⟩).toNatTrans.app q =
          (((EtaleSiteHom.iso f).hom.as.app ⟨op T⟩).toNatTrans.app q) ≫
            (((EtaleSiteHom.iso g).hom.as.app ⟨op T⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ f).hom.app (op T) q.down.as)))) := by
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
      rfl

end HodgeAtoms.Stack
