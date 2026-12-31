module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Étale charts of a stack through a 2-Cartesian square

An étale chart of the source of `i : F ⟶ X` whose composite to `X` factors through a chart `V` of
`X` maps to the chart of `F` obtained from `V` by a 2-Cartesian square.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A strong transformation between the stacks of two algebraic spaces is the one induced by its
underlying map of sheaves. -/
private theorem ofPresheafMap_homOfStrongTrans_algSpace {A B : AlgSpace.{u}}
    (m : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor) :
    CategoryTheory.Pseudofunctor.ofPresheafMap (homOfStrongTrans m) = m := by
  apply strongTrans_eq_of_pt
  intro T x
  rfl

/-- A strong transformation from the stack of an algebraic space `W` to that of `U`, compatible up
to a 2-cell with étale maps to `F`, gives a map of étale charts of `F`. -/
private theorem nonempty_hom_of_strongTrans {F : StackInGroupoids.{u}}
    (W U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (m : (ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace U.V).toSchPseudofunctor)
    (e : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ F.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory W.v (m ≫ U.v)) :
    Nonempty (W ⟶ U) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : W.V.obj ⟶ U.V.obj,
      CategoryTheory.Pseudofunctor.ofPresheafMap φ = m :=
    ⟨homOfStrongTrans m, ofPresheafMap_homOfStrongTrans_algSpace m⟩
  exact ⟨(⟨ObjectProperty.homMk φ, e⟩ : EtaleSiteHom W U)⟩

/-- In a 2-Cartesian square with corners `P`, `B`, `C`, `D`, a map `a : T ⟶ B` and a map
`b : T ⟶ C` with a 2-cell between the composites to `D` lift to a map `T ⟶ P` over `B`. -/
private theorem exists_lift_of_isTwoCartesian {T P B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom P B} {left : StackInGroupoids.Hom P C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom)
    (a : T.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (b : T.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (e : @Iso (T.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a ≫ right) (b ≫ bottom)) :
    ∃ m : T.toSchPseudofunctor ⟶ P.toSchPseudofunctor,
      Nonempty (@Iso (T.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a (m ≫ top)) := by
  obtain ⟨cell, hL⟩ := hsq.exists_lift_isEquivalence
  let L : P.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell
  letI : ∀ c : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app c).toFunctor.IsEquivalence :=
    fun c => hL c.as
  let E : Bicategory.Equivalence P.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom) :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L
  let t : T.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom a b e
  let p : TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom
  have e1 : t ≫ p ≅ a := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom a b e
  have e2 : L ≫ p ≅ top :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom top left cell
  have e3 : E.inv ≫ L ≅ 𝟙 _ := E.counit
  exact ⟨t ≫ E.inv, ⟨e1.symm ≪≫ Bicategory.whiskerLeftIso t ((λ_ p).symm ≪≫
    Bicategory.whiskerRightIso e3.symm p ≪≫ α_ E.inv L p ≪≫
      Bicategory.whiskerLeftIso E.inv e2) ≪≫ (α_ t E.inv top).symm⟩⟩

/-- Let `U` be an étale chart of `F` and `V` one of `X`, forming a 2-Cartesian square over
`i : F ⟶ X`. An étale chart `W` of `F` with a map to `V` compatible with `i` up to a 2-cell maps
to `U` over `F`. -/
theorem nonempty_etaleHom_of_isTwoCartesian {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X}
    (U W : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {g : StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace V.V)}
    (hsq : IsTwoCartesian (A := ofAlgSpace U.V) (C := ofAlgSpace V.V) U.v g i V.v)
    (b : (ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor)
    (e : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (W.v ≫ i) (b ≫ V.v)) :
    Nonempty (W ⟶ U) := by
  obtain ⟨m, ⟨e'⟩⟩ := exists_lift_of_isTwoCartesian (T := ofAlgSpace W.V) hsq W.v b e
  exact nonempty_hom_of_strongTrans W U m e'

end HodgeAtoms
