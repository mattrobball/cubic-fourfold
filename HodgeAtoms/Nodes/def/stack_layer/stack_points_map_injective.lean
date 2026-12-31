module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans

/-! # Injectivity on stack points of a fully faithful morphism of stacks

The map on sets of points induced by a morphism of stacks in groupoids is injective whenever
each fibre functor is fully faithful (Stacks Project, tag 0500): if two field points of the
source have the same image point in the target, they are related over a single common field, and
the isomorphism over it lifts through the fibre. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on sets of points induced by a morphism of stacks in groupoids is injective when
every fibre functor is fully faithful: if the images of two field points agree over a common
field, the comparison isomorphism in the target fibre lifts through the source fibre by full
faithfulness, so the two source field points are related over the same common field.
(Stacks Project, tag 0500.) -/
@[blueprint "def.stack_layer.stack_points_map_injective"]
theorem stackPointsMap_injective_of_fullyFaithful {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (hφ : ∀ U : Scheme.{u}, CategoryTheory.Functor.FullyFaithful ((φ.app ⟨op U⟩).toFunctor)) :
    Function.Injective (stackPointsMap φ) := by
  intro u v huv
  induction u using Quot.ind with
  | mk a =>
    induction v using Quot.ind with
    | mk b =>
      obtain ⟨S, hS, x⟩ := a
      obtain ⟨S', hS', x'⟩ := b
      rw [stackPointsMap_mk, stackPointsMap_mk] at huv
      -- The relation generating the points of `Y` is an equivalence relation (tag 04XF, via
      -- `rel_trans`), so the two image representatives agree over a single common field.
      have equiv : Equivalence (StackPoints.Rel (X := Y)) :=
        ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
          fun {_ _} h => by
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
            exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
          fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
            (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
      have hrel : StackPoints.Rel ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩
          ⟨S', hS', (φ.app (.mk (op S'))).toFunctor.obj x'⟩ :=
        equiv.eqvGen_iff.mp
          (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
            (Quot.eqvGen_exact huv))
      obtain ⟨L, hL, i, j, ⟨τ⟩⟩ := StackPoints.rel_iff.mp hrel
      -- Lift the comparison isomorphism through the fully faithful fibre over `L`.
      let ηi := (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app x
      let ηj := (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app x'
      exact Quot.sound ⟨L, hL, i, j,
        ⟨(hφ L).preimageIso (ηi ≪≫ τ ≪≫ ηj.symm)⟩⟩

end HodgeAtoms.Stack
