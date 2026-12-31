module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of one 2-fibre product transports across an equivalence of the
2-fibre-product pseudofunctors when the inverse equivalence preserves the test-scheme coordinate. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.spaceRep_transport"]
theorem spaceRep_transport_of_bicategory_equiv
    {P : BaseHomProperty.{u}}
    {F G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (δ : F ⟶ G) (g : G ⟶ H)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)))
    (hSnd : ∀ (b : Scheme.{u}ᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj ⟨b⟩),
      ((e.inv.app ⟨b⟩).toFunctor.obj x).snd = x.snd)
    (R : SpaceRep (δ ≫ g) (t ≫ g)) (hP : P R.toBase) :
    ∃ R' : SpaceRep δ t, P R'.toBase := by
  have hEq : ∀ b, ((R.equiv b) ⋙ (e.inv.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hψ : ((e.inv.app ⟨b⟩).toFunctor).IsEquivalence := by
      let huI : (𝟙 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).obj ⟨b⟩)) ≅
          ((e.hom ≫ e.inv).app ⟨b⟩) :=
        { hom := e.unit.hom.as.app ⟨b⟩,
          inv := e.unit.inv.as.app ⟨b⟩,
          hom_inv_id := congrArg (fun m => m.as.app ⟨b⟩) e.unit.hom_inv_id,
          inv_hom_id := congrArg (fun m => m.as.app ⟨b⟩) e.unit.inv_hom_id }
      let hcI : ((e.inv ≫ e.hom).app ⟨b⟩) ≅
          (𝟙 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj ⟨b⟩)) :=
        { hom := e.counit.hom.as.app ⟨b⟩,
          inv := e.counit.inv.as.app ⟨b⟩,
          hom_inv_id := congrArg (fun m => m.as.app ⟨b⟩) e.counit.hom_inv_id,
          inv_hom_id := congrArg (fun m => m.as.app ⟨b⟩) e.counit.inv_hom_id }
      let adjCat : Bicategory.Adjunction (e.hom.app ⟨b⟩) (e.inv.app ⟨b⟩) :=
        { unit := e.unit.hom.as.app ⟨b⟩,
          counit := e.counit.hom.as.app ⟨b⟩,
          left_triangle := congrArg (fun m => m.as.app ⟨b⟩) e.left_triangle_hom,
          right_triangle := congrArg (fun m => m.as.app ⟨b⟩) e.right_triangle_hom }
      have hui : ∀ X, IsIso ((Adjunction.ofCat adjCat).unit.app X) := fun X =>
        NatIso.hom_app_isIso (Cat.Hom.toNatIso huI) X
      have hci : ∀ Y, IsIso ((Adjunction.ofCat adjCat).counit.app Y) := fun Y =>
        NatIso.hom_app_isIso (Cat.Hom.toNatIso hcI) Y
      have := hui
      have := hci
      exact Equivalence.isEquivalence_inverse (Adjunction.toEquivalence
        (Adjunction.ofCat adjCat))
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) hψ
  have hNat : ∀ b b' (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor ⋙
          (R.equiv b' ⋙ (e.inv.app ⟨b'⟩).toFunctor) ≅
        (R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u := by
    intro b b' u
    have h1 := Functor.isoWhiskerRight (R.naturality u) (e.inv.app ⟨b'⟩).toFunctor
    have h2 := Functor.associator (R.equiv b) (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (δ ≫ g) (t ≫ g) u)
      (e.inv.app ⟨b'⟩).toFunctor
    have h3 := Functor.isoWhiskerLeft (R.equiv b)
      (Cat.Hom.toNatIso (e.inv.naturality u.toLoc) :
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (δ ≫ g) (t ≫ g) u ⋙ (e.inv.app ⟨b'⟩).toFunctor ≅
          (e.inv.app ⟨b⟩).toFunctor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u)
    have h4 := (Functor.associator (R.equiv b) (e.inv.app ⟨b⟩).toFunctor
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u)).symm
    exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4
  let R' : SpaceRep δ t :=
    { space := R.space, isAlgebraicSpace := R.isAlgebraicSpace,
      equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor,
      isEquivalence := hEq, naturality := fun {b b'} u => hNat b b' u }
  refine ⟨R', ?_⟩
  have hbase : R'.toBase = R.toBase := by
    ext b x
    exact congrArg (pt (yoneda.obj T)) (hSnd b ((R.equiv b).obj ⟨⟨x⟩⟩))
  exact hbase ▸ hP

end HodgeAtoms.Stack
