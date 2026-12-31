module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- Invariance of a functor to types passes to its discrete pseudofunctor. -/
theorem promote_discrete_invariant {B : Type (u + 1)} [Category.{u} B]
    (g : B ⥤ B) (P : B ⥤ Type u) (h : g ⋙ P = P) :
    g.toPseudofunctor.comp (P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' =
      (P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  have promote {C : Type (u + 1)} [Category.{u} C]
      {D : Type (u + 1)} [Category.{u} D] (f : C ⥤ D) (K : D ⥤ Cat.{u, u + 1}) :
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

  rw [promote, ← Functor.assoc, h]

/-- Restriction along a group endomorphism preserves the action on the base point. -/
theorem point_action_restrictGroup {S : Scheme.{u}} {G : Grp (Over S)} (ρ : G ⟶ G)
    [ModObj G.X (Over.mk (𝟙 S))]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (A.restrictGroup (yonedaGrp.map ρ)).action = A.action := by
  let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ) (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  let P := schemeActionPoints G (Over.mk (𝟙 S))
  have h : g ⋙ P = P := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    apply ConcreteCategory.hom_ext
    intro z
    exact Over.mkIdTerminal.hom_ext _ _
  change g.toPseudofunctor.comp A.action = A.action
  rw [hA]
  exact promote_discrete_invariant g P h

end HodgeAtoms.Stack
