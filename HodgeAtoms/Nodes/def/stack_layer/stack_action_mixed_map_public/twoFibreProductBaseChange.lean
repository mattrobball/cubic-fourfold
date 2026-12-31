module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)




/-- Base change of a morphism `u : X ⟶ Y` of stacks over `S` compatible with morphisms
`qX : X ⟶ Z` and `qY : Y ⟶ Z` via an invertible modification `θf : u ≫ qY ≅ qX`, along a
morphism `c : B ⟶ Z`: the canonical lift into the 2-fibre product `Y ×_Z B` of the cone with
legs `π₁ ≫ u` and `π₂` and with 2-cell `θf` whiskered by `π₁` followed by the commutation
modification of `X ×_Z B`. -/
def StackOver.twoFibreProductBaseChange {S : Scheme.{u}} {X Y Z B : StackOver S}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom B Z)
    (u : StackOver.Hom X Y)
    (θf : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) :
    StackOver.Hom (StackOver.twoFibreProduct qX c) (StackOver.twoFibreProduct qY c) :=
  let qXL : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qX.left
  let qYL : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qY.left
  let cL : B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := c.left
  let uL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := u.left
  let π₁X : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL cL
  (StackOver.twoFibreProductLiftWithCells qY c
    (StackOver.Hom.mk' (π₁X ≫ uL)
      (fun T x => u.str_app T ((π₁X.app ⟨op T⟩).toFunctor.obj x)))
    (StackOver.twoFibreProductSnd qX c)
    ((α_ π₁X uL qYL) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
      twoFibreProductComm.{u, u + 1} qXL cL)).1





end HodgeAtoms.Stack
