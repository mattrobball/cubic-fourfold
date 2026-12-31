module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Test properness using the field-point map of each base-changed projection. -/
theorem IsProperMorphismDMStacks.iff_stackPointsMap {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) :
    IsProperMorphismDMStacks hX hY p ↔
      let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
          dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
            dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
        stackPointsMap (X := twoFibreProductStack p.left t)
          (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
          (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
          @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
          @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
          @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
          (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)),
          LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
            (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))))) ∧
      (∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
          (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
          (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor),
          eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
            δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
              (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left ∧
          IsProperStack δ) ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
          @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
            (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  have hmap {A C : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A C) :
      Classical.choose (points_map_continuous f) = stackPointsMap f := by
    rw [pointsMaps_choose_eq]
    funext x
    induction x using Quot.ind with
    | _ q =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous f)).2 q
  have hproj (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X) :=
    hmap (A := twoFibreProductStack p.left t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)
  simp only [IsProperMorphismDMStacks, ← hproj]

end HodgeAtoms.Stack
