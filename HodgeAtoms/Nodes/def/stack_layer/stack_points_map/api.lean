module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct

private theorem stackPointsMap_mk_carrier {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (S : Scheme.{u}) (hS : IsSpecOfField S)
    (x : X.toSchPseudofunctor.obj (.mk (op S))) :
    stackPointsMap φ
        ((dmFiniteTypeProperStacks_points_eq_stackPoints X).symm ▸
          (StackPoints.mk ⟨S, hS, x⟩ : StackPoints X)) =
      (dmFiniteTypeProperStacks_points_eq_stackPoints Y).symm ▸
        (StackPoints.mk ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints Y) := by
  simpa only [StackPoints.mk_eq_quot_mk, dmFiniteTypeProperStacks_points_eq_stackPoints] using
    (stackPointsMap_mk φ S hS x)

/-- Composition of morphisms of stacks induces composition of their point maps, and a natural
isomorphism of the composite with a third morphism leaves the resulting map unchanged. -/
@[blueprint "stack_points_map_comp_of_iso"]
theorem stackPointsMap_comp_of_iso {X Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (ψ : StackInGroupoids.Hom Y Z)
    (χ : StackInGroupoids.Hom X Z)
    (e : @Iso (X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (CategoryTheory.Pseudofunctor.StrongTrans.vcomp φ ψ) χ) :
    stackPointsMap ψ ∘ stackPointsMap φ = stackPointsMap χ := by
  funext p
  let p' : StackPoints X := dmFiniteTypeProperStacks_points_eq_stackPoints X ▸ p
  have hp : (dmFiniteTypeProperStacks_points_eq_stackPoints X).symm ▸ p' = p := by
    simp [p']
  rw [← hp]
  refine StackPoints.ind ?_ p'
  rintro ⟨S, hS, x⟩
  have hφ :
      stackPointsMap φ (StackPoints.mk ⟨S, hS, x⟩ : StackPoints X) =
        (dmFiniteTypeProperStacks_points_eq_stackPoints Y).symm ▸
          (StackPoints.mk ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints Y) := by
    exact stackPointsMap_mk_carrier φ S hS x
  have hψ :
      stackPointsMap ψ
          ((dmFiniteTypeProperStacks_points_eq_stackPoints Y).symm ▸
            (StackPoints.mk ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints Y)) =
        (dmFiniteTypeProperStacks_points_eq_stackPoints Z).symm ▸
          (StackPoints.mk ⟨S, hS, (ψ.app (.mk (op S))).toFunctor.obj
            ((φ.app (.mk (op S))).toFunctor.obj x)⟩ : StackPoints Z) := by
    exact stackPointsMap_mk_carrier ψ S hS _
  have hχ :
      stackPointsMap χ (StackPoints.mk ⟨S, hS, x⟩ : StackPoints X) =
        (dmFiniteTypeProperStacks_points_eq_stackPoints Z).symm ▸
          (StackPoints.mk ⟨S, hS, (χ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints Z) := by
    exact stackPointsMap_mk_carrier χ S hS x
  have hcomp :
      ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp φ ψ).app (.mk (op S))).toFunctor.obj x =
        (ψ.app (.mk (op S))).toFunctor.obj ((φ.app (.mk (op S))).toFunctor.obj x) := by
    rfl
  have hIso := (Cat.Hom.toNatIso
    (CategoryTheory.Pseudofunctor.StrongTrans.isoApp e (.mk (op S)))).app x
  have hnative :
      StackPoints.mk ⟨S, hS, (ψ.app (.mk (op S))).toFunctor.obj
        ((φ.app (.mk (op S))).toFunctor.obj x)⟩ =
      StackPoints.mk ⟨S, hS, (χ.app (.mk (op S))).toFunctor.obj x⟩ := by
    rw [← hcomp]
    exact StackPoints.mk_eq_of_pullback_iso hS hS hS (𝟙 S) (𝟙 S)
      ((Z.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso hIso)
  calc
    stackPointsMap ψ (stackPointsMap φ (StackPoints.mk ⟨S, hS, x⟩ : StackPoints X)) =
        (dmFiniteTypeProperStacks_points_eq_stackPoints Z).symm ▸
          (StackPoints.mk ⟨S, hS, (ψ.app (.mk (op S))).toFunctor.obj
            ((φ.app (.mk (op S))).toFunctor.obj x)⟩ : StackPoints Z) := by
      exact (congrArg (stackPointsMap ψ) hφ).trans hψ
    _ = (dmFiniteTypeProperStacks_points_eq_stackPoints Z).symm ▸
          (StackPoints.mk ⟨S, hS, (χ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints Z) :=
      congrArg (fun q : StackPoints Z =>
        (dmFiniteTypeProperStacks_points_eq_stackPoints Z).symm ▸ q) hnative
    _ = stackPointsMap χ (StackPoints.mk ⟨S, hS, x⟩ : StackPoints X) := hχ.symm

end HodgeAtoms.Stack
