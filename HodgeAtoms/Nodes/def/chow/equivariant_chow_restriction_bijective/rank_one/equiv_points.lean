module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An equivalence of stacks is bijective on points. -/
theorem stackPointsMap_bijective_of_isFiberwiseEquiv {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hf : f.IsFiberwiseEquiv) :
    Function.Bijective (stackPointsMap f) := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hf
  refine ⟨stackPointsMap_injective_of_fullyFaithful f fun U => ?_, fun p => ?_⟩
  · have := hf U
    exact Functor.FullyFaithful.ofFullyFaithful _
  · induction p using Quot.ind with
    | mk a =>
      have := hf a.S
      let F := (f.app ⟨op a.S⟩).toFunctor
      let e : F.obj (F.objPreimage a.x) ≅ a.x := F.objObjPreimageIso a.x
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, F.objPreimage a.x⟩, ?_⟩
      have hm := StackPoints.mk_eq_of_pullback_iso (X := Y) a.isSpecOfField a.isSpecOfField
        a.isSpecOfField (𝟙 a.S) (𝟙 a.S)
        ((Y.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso e)
      rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hm
      exact (stackPointsMap_mk f a.S a.isSpecOfField _).trans hm

/-- A map of stacks with a two-sided inverse up to isomorphism is an equivalence. -/
theorem isFiberwiseEquiv_of_inverse {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y X)
    (h₁ : Nonempty (@Iso (X.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp g) (𝟙 _)))
    (h₂ : Nonempty (@Iso (Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp f) (𝟙 _))) :
    f.IsFiberwiseEquiv := by
  obtain ⟨i⟩ := h₁
  obtain ⟨j⟩ := h₂
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro U
  let F := (f.app ⟨op U⟩).toFunctor
  let G := (g.app ⟨op U⟩).toFunctor
  let i' : F ⋙ G ≅ 𝟭 _ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op U⟩)
  let j' : G ⋙ F ≅ 𝟭 _ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp j ⟨op U⟩)
  exact Functor.IsEquivalence.mk' G i'.symm j'

end HodgeAtoms.Stack
