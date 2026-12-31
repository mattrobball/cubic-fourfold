module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option maxRecDepth 2048 in
/-- Equivalent overlap presentations of two morphisms into charts over a common source
have the same pulled-back saturated image on that source. -/
@[blueprint "closed_substack_etale_descent_effectivity_saturated_image_equiv"]
theorem closedSubstack_etale_descent_effectivity_saturated_image_equiv
    {P Q R S S' : SchPseudofunctor.{u}}
    (a : P ⟶ S) (a' : Q ⟶ S') (q : R ⟶ S) (q' : R ⟶ S')
    (e : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} a q)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} a' q'))
    (θ : Nonempty (e.hom ≫ snd[a', q'] ≅ snd[a, q])) :
    inverseImage q (saturatedImage a) = inverseImage q' (saturatedImage a') := by
  obtain ⟨θ⟩ := θ
  -- The essential images of the two second projections agree in each fibre.
  have hess : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ),
      ((snd[a, q].app T).toFunctor).essImage =
        ((snd[a', q'].app T).toFunctor).essImage := by
    intro T
    haveI : ((e.hom.app T).toFunctor).IsEquivalence := e.isEquivalence_hom_app T
    have hnat : ((e.hom ≫ snd[a', q']).app T).toFunctor ≅
        (snd[a, q].app T).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ T)
    have h1 : (((e.hom.app T).toFunctor) ⋙ ((snd[a', q'].app T).toFunctor)).essImage =
        ((snd[a', q'].app T).toFunctor).essImage :=
      Functor.essImage_comp_of_essSurj
    have h2 : (((e.hom ≫ snd[a', q']).app T).toFunctor).essImage =
        ((snd[a, q].app T).toFunctor).essImage :=
      Functor.essImage_eq_of_natIso hnat
    exact h2.symm.trans h1
  -- In each fibre, `r` lies in the essential image of `f` under `g` exactly when it
  -- lies in the essential image of the second projection of the 2-fibre product.
  have key : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ H) (g : G ⟶ H)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (r : G.obj T),
      ((f.app T).toFunctor).essImage ((g.app T).toFunctor.obj r) ↔
        (((snd[f, g]).app T).toFunctor).essImage r := by
    intro F G H f g T r
    constructor
    · rintro ⟨p, ⟨φ⟩⟩
      exact ⟨⟨p, r, φ⟩, ⟨Iso.refl r⟩⟩
    · rintro ⟨w, ⟨ψ⟩⟩
      exact ⟨w.fst, ⟨w.iso ≪≫ (g.app T).toFunctor.mapIso ψ⟩⟩
  have hprop : (inverseImage q (saturatedImage a)).prop =
      (inverseImage q' (saturatedImage a')).prop := by
    funext T
    funext r
    apply propext
    rw [inverseImage_prop_iff, inverseImage_prop_iff, saturatedImage_prop_iff,
      saturatedImage_prop_iff, key a q T r, key a' q' T r, hess T]
  exact congrArg Pseudofunctor.ObjectProperty.mk hprop

end HodgeAtoms.IntrinsicConeDescent
