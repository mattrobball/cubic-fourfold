module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on point spaces induced by a morphism of stacks that is an equivalence (with
inverse `ψ` and invertible 2-cells `φ ≫ ψ ≅ 𝟙`, `ψ ≫ φ ≅ 𝟙`) is a homeomorphism, realised
by `stackPointsMap φ`. -/
@[blueprint "closed_stack_points_equivalence_homeomorph"]
theorem closedStackPointsEquivalenceHomeomorph {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (ψ : StackInGroupoids.Hom Y X)
    (h1 : Nonempty (φ ≫ ψ ≅ 𝟙 X.toSchPseudofunctor))
    (h2 : Nonempty (ψ ≫ φ ≅ 𝟙 Y.toSchPseudofunctor)) :
    ∃ e : @Homeomorph (dmFiniteTypeProperStacks.points X)
        (dmFiniteTypeProperStacks.points Y)
        (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y),
      ⇑e = stackPointsMap (X := X) (Y := Y) φ := by
  obtain ⟨m₁⟩ := h1
  obtain ⟨m₂⟩ := h2
  -- The fibrewise isomorphism extracted from an isomorphism of strong transformations.
  have pointIso : ∀ {Z W : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z W)
      (g : StackInGroupoids.Hom W Z)
      (m : (f ≫ g) ≅ 𝟙 Z.toSchPseudofunctor) (S : Scheme.{u})
      (x : Z.toSchPseudofunctor.obj (.mk (op S))),
      (Z.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
          ((g.app (.mk (op S))).toFunctor.obj ((f.app (.mk (op S))).toFunctor.obj x)) ≅
        (Z.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj x := by
    intro Z W f g m S x
    have e0 := ((Cat.Hom.toNatIso ⟨m.hom.as.app (.mk (op S)), m.inv.as.app (.mk (op S)),
      congrArg (fun e => e.as.app (.mk (op S))) m.hom_inv_id,
      congrArg (fun e => e.as.app (.mk (op S))) m.inv_hom_id⟩)).app x
    exact ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op S)))).app _ ≪≫ e0) ≪≫
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op S)))).app _).symm
  have hcont : ∀ {Z W : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z W),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z)
        (dmFiniteTypeProperStacks.pointsTopology W) (stackPointsMap f) := by
    intro Z W f
    obtain ⟨f', hf', hfield⟩ := stackPoints_map_continuous f
    have hEq : f' = stackPointsMap f := by
      funext y
      refine Quot.ind (β := fun y' => f' y' = stackPointsMap f y') ?_ y
      intro a
      exact (hfield a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
    rw [← hEq]
    exact hf'
  -- left inverse
  have left_inv : Function.LeftInverse (stackPointsMap ψ)
      (stackPointsMap φ) := by
    intro y
    refine Quot.ind (β := fun y' =>
      stackPointsMap ψ (stackPointsMap φ y') = y') ?_ y
    intro a
    rw [stackPointsMap_mk φ a.S a.isSpecOfField a.x]
    rw [stackPointsMap_mk ψ a.S a.isSpecOfField ((φ.app (.mk (op a.S))).toFunctor.obj a.x)]
    exact Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S,
      ⟨pointIso φ ψ m₁ a.S a.x⟩⟩
  -- right inverse
  have right_inv : Function.RightInverse (stackPointsMap ψ)
      (stackPointsMap φ) := by
    intro y
    refine Quot.ind (β := fun y' =>
      stackPointsMap φ (stackPointsMap ψ y') = y') ?_ y
    intro a
    rw [stackPointsMap_mk ψ a.S a.isSpecOfField a.x]
    rw [stackPointsMap_mk φ a.S a.isSpecOfField ((ψ.app (.mk (op a.S))).toFunctor.obj a.x)]
    exact Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S,
      ⟨pointIso ψ φ m₂ a.S a.x⟩⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  let h : dmFiniteTypeProperStacks.points X ≃ₜ dmFiniteTypeProperStacks.points Y :=
    { toEquiv := ⟨stackPointsMap φ, stackPointsMap ψ, left_inv, right_inv⟩
      continuous_toFun := hcont φ
      continuous_invFun := hcont ψ }
  exact ⟨h, rfl⟩

end HodgeAtoms.Stack
