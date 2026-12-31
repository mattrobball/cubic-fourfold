module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_hom_of_models
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u u₁ u₂ v₁ v₂

namespace HodgeAtoms.Stack

/-- Composing a functor promotion with a promoted functor to `Cat` is the promotion of the
composite functor. -/
private theorem toPseudofunctor_comp_toPseudofunctor'_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (f : C ⥤ D) (K : D ⥤ Cat.{u, u + 1}) :
    f.toPseudofunctor.comp K.toPseudofunctor' = (f ⋙ K).toPseudofunctor' := by
  rw [← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' K,
    ← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' (f ⋙ K)]
  have hext (P Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
      (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
      (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
      P = Q := by
    cases P
    cases Q
    rw [@Pseudofunctor.mk.injEq]
    exact ⟨h, hi, hc⟩
  apply hext
  · have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete C) Cat.{u, u + 1})
        (h : P.toPrelaxFunctorStruct.toPrefunctor = Q.toPrelaxFunctorStruct.toPrefunctor) :
        P = Q := by
      cases P with
      | mk ps pi pc =>
        cases Q with
        | mk qs qi qc =>
          cases ps
          cases qs
          rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
          obtain rfl := h
          refine ⟨rfl, heq_of_eq ?_⟩
          funext a b x y w
          obtain rfl := LocallyDiscrete.eq_of_hom w
          rw [Subsingleton.elim w (CategoryStruct.id x)]
          exact (pi x).trans (qi x).symm
    exact prelaxExt _ _ rfl
  · apply heq_of_eq
    funext a
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapId f K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' a).symm
  · apply heq_of_eq
    funext a b c x y
    exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapComp f K
      (𝟭 Cat.{u, u + 1}).toPseudofunctor' x y).symm

/-- The discrete-category functor on a presheaf of types is the functor underlying the
discrete pseudofunctor of the presheaf. -/
private theorem comp_discreteCat_eq_ofPresheafFunctor {S : Scheme.{u}} (R : (Over S)ᵒᵖ ⥤ Type u) :
    R ⋙ discreteCat.{u, u + 1} = Pseudofunctor.ofPresheafFunctor.{u + 1} R := by
  refine CategoryTheory.Functor.ext (fun X => Eq.refl _) (fun X Y f => ?_)
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun a => Eq.refl _) (fun a b h => ?_)
  refine (⟨fun m₁ m₂ => by cases m₁; cases m₂; rfl⟩ : Subsingleton _).elim _ _

/-- Restricting the labelled points of a `G`-scheme along the identity-label section gives
its functor of points. -/
private theorem singleObjSection_toFunctor_comp_schemeActionPoints {S : Scheme.{u}}
    (G : Grp (Over S)) (P : Over S) [ModObj G.X P] :
    (yonedaGrp.obj G).singleObjSection.toFunctor ⋙ schemeActionPoints G P = yoneda.obj P := by
  refine CategoryTheory.Functor.ext (fun U => Eq.refl _) (fun U V f => ?_)
  apply ConcreteCategory.hom_ext
  intro q
  change (show V.unop ⟶ G.X from
    ((yonedaGrp.obj G).singleObjSection.toFunctor.map f).fiber) • (f.unop ≫ q) = f.unop ≫ q
  have hf : (show V.unop ⟶ G.X from
    ((yonedaGrp.obj G).singleObjSection.toFunctor.map f).fiber) = 1 := by rfl
  rw [hf, one_smul]

/-- When the acted-on stack is represented by a scheme, its action quotient
recovers the quotient of the scheme by the group action. -/
@[blueprint "stack_action_quotient_scheme"]
theorem stackActionQuotient_ofScheme {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (P : Over S) [ModObj G.X P] :
    ∃ (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val),
      X.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P) ∧
      A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ∧
      ∃ e : StackOver.Hom (stackActionQuotient G X A) (quotientStackOver G.X P),
        ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence := by
  let F := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)
  have hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩) := by
    intro U
    infer_instance
  have hS : F.IsStack (Scheme.fppfTopology.over S) := by
    apply (Pseudofunctor.isStack_ofPresheaf_iff _ _).2
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj P)
  let X : FppfSliceStack S := ⟨F, hG, hS⟩
  have hrestrict : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
      ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') = F := by
    rw [toPseudofunctor_comp_toPseudofunctor'_eq, ← CategoryTheory.Functor.assoc,
      singleObjSection_toFunctor_comp_schemeActionPoints, comp_discreteCat_eq_ofPresheafFunctor]
    show (Pseudofunctor.ofPresheafFunctor (yoneda.obj P)).toPseudofunctor' =
      Pseudofunctor.ofPresheaf (yoneda.obj P)
    exact Eq.refl _
  let A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val :=
    ⟨(schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor', hrestrict⟩
  refine ⟨X, A, rfl, rfl, ?_⟩
  obtain ⟨t, ht⟩ := schemeQuotientTotalEquivalence G P A rfl
  have h := stackActionQuotient_isStack G X A (stackActionQuotientSlicePresentation G X A).1
    (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  exact StackOver.exists_ofSlice_hom_of_models h.1
    (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G.X P U.unop)))
    h.2 (quotientSlice_isStack G.X P) (stackActionQuotientProjection G A)
    (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G X A).2.property t.functor ht

end HodgeAtoms.Stack
