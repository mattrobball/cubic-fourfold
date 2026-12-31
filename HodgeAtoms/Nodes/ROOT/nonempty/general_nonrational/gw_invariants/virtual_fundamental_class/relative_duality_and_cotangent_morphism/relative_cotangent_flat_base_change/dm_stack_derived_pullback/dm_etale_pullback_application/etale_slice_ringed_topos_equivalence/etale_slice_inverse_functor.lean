module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and a chart U=(V,v), define the functor G : X_et/U → (h_V)_et by retaining the space of a slice object and giving it the map to V underlying its slice arrow. On a morphism retain the map of spaces and take the unique modification over the discrete stack of V supplied by the slice triangle. -/
@[blueprint "etale_slice_inverse_functor"]
def sliceForgetFunctor {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Over U ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor where
  obj A :=
    ⟨A.left.V, HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ A.hom).hom,
      (isEtaleSpaceHom_iff _).1 (etaleSiteHom_isEtale X hX A.hom)⟩
  map {A B} f := by
    let g : EtaleSiteHom A.left B.left := f.left
    refine EtaleSiteHom.ofComponents g.φ (fun T x => ?_) (fun {_ T'} _ _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (F := U.V.obj) (T := T'.unop) _ _).elim _ _)
    have h := congrArg (fun k => (EtaleSiteHom.φ k).hom) (Over.w f)
    let p := congrFun (congrArg (fun η => (η.app T : A.left.V.obj.obj T → U.V.obj.obj T)) h) x
    exact CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (P := U.V.obj) (X := T) p.symm
  map_id := by
    intro A
    exact EtaleSiteHom.ext_α rfl (fun T _ =>
      heq_of_eq
        ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (F := U.V.obj) (T := T.unop) _ _).elim _ _))
  map_comp := by
    intros A B C f g
    exact EtaleSiteHom.ext_α rfl (fun T _ =>
      heq_of_eq
        ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (F := U.V.obj) (T := T.unop) _ _).elim _ _))

end HodgeAtoms.Stack
