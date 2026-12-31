module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- A cone from a scheme stack to `W` and to the chart `VA` which agrees over the algebraic
space `A` lifts to the 2-cartesian pullback `W'`, with invertible comparisons to the two
coned maps. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_presentation_pullback_lift"]
theorem presentationPullbackLift
    (W W' : StackInGroupoids.{u})
    (V VA P : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (a : yoneda.obj VA ⟶ A.obj)
    (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (pV : P ⟶ V) (pVA : P ⟶ VA)
    (heq : yoneda.map pV ≫ homOfStrongTrans (v.vcomp h) = yoneda.map pVA ≫ a) :
    ∃ l : StackInGroupoids.Hom (schemeStack P) W',
      Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (l.vcomp fst)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v)) ∧
      Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ (schemeStack VA).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (l.vcomp snd)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA))) := by
  classical
  obtain ⟨cellW, hlift⟩ := hCart.exists_lift_isEquivalence
  have hcell : @Iso ((schemeStack P).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v).vcomp h)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom a)) := by
    let e_vh := (mapNatTransHomOfStrongTransIso (v.vcomp h)).symm
    exact (Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) _ _ _).trans
      ((Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) e_vh).trans
        ((Pseudofunctor.ofPresheafMapComp _ _).symm.trans
          ((eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom heq)).trans
            (Pseudofunctor.ofPresheafMapComp _ _))))
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
    (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW
  haveI : ∀ b : Scheme.{u}ᵒᵖ, (L.app ⟨b⟩).toFunctor.IsEquivalence := fun b => hlift b
  let E := L.equivalenceOfIsEquivalence
  let coneLift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
    (HodgeAtoms.Stack.ofPresheafHom a)
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v)
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA)) hcell
  refine ⟨coneLift.vcomp E.inv, ⟨?_⟩, ⟨?_⟩⟩
  · have s1 := Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift E.inv fst
    have s2 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift
      (Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) E.inv
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).symm)
    have s3 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift
      (Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) E.inv L
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a))).symm
    have s4 := (Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (E.inv ≫ L)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a))).symm
    have s5 := Bicategory.whiskerRightIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      (Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
        coneLift E.counit)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h (HodgeAtoms.Stack.ofPresheafHom a))
    have s6 := Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (𝟙 _) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a))
    have s7 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (Bicategory.leftUnitor
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h (HodgeAtoms.Stack.ofPresheafHom a)))
    have s8 := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} h
      (HodgeAtoms.Stack.ofPresheafHom a)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA)) hcell
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  · have s1 := Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift E.inv snd
    have s2 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift
      (Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) E.inv
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).symm)
    have s3 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift
      (Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) E.inv L
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a))).symm
    have s4 := (Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (E.inv ≫ L)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a))).symm
    have s5 := Bicategory.whiskerRightIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      (Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
        coneLift E.counit)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h (HodgeAtoms.Stack.ofPresheafHom a))
    have s6 := Bicategory.associator (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (𝟙 _) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a))
    have s7 := Bicategory.whiskerLeftIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      coneLift (Bicategory.leftUnitor
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h (HodgeAtoms.Stack.ofPresheafHom a)))
    have s8 := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} h
      (HodgeAtoms.Stack.ofPresheafHom a)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA)) hcell
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))

end HodgeAtoms.Stack
