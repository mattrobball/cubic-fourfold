module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.base_change_points_homeomorph

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- For a scheme `U` of the big fppf site of `S`, the base change of the structure morphism of
`toAlgebraicStack B S hS 𝒳` along any 1-morphism `schemeStack U ⟶ S` is closed on points
(StacksFrontier) exactly when the base-change points projection of `𝒳` along `U ⟶ S`
(dmFiniteTypeProperStacks) is a closed map. -/
@[blueprint "def.stack_layer.stacks_bridge.base_change_points"]
theorem isClosed_baseChange_iff_isClosedMap_baseChangePointsProjection
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsClosed B S hS
        (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
          (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
            (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).fst ↔
      @IsClosedMap
        (dmFiniteTypeProperStacks.baseChangePoints 𝒳 (Over.mk U.hom.hom))
        (Points (yoneda.obj U.left.obj))
        (dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 (Over.mk U.hom.hom))
        inferInstance
        (dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom)) := by
  obtain ⟨φ, ψ, hcomm⟩ :=
    exists_homeomorph_baseChangePoints.{u, w} B S hS 𝒳 h𝒳 hA U g
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
    (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).pt.val
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val
  letI := dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 (Over.mk U.hom.hom)
  -- the projection on the StacksFrontier side is `ψ⁻¹ ∘ proj ∘ φ`
  have hfun : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
      (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).fst =
      ψ.symm ∘ dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom) ∘ φ := by
    funext p
    simp only [Function.comp_apply, ← hcomm p, Homeomorph.symm_apply_apply]
  have hproj : dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom) =
      ψ ∘ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
          (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
            (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).fst ∘ φ.symm := by
    funext q
    simp only [Function.comp_apply, hcomm, Homeomorph.apply_symm_apply]
  change IsClosedMap (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS _) ↔ _
  constructor
  · intro h
    rw [hproj]
    exact ψ.isClosedMap.comp (h.comp φ.symm.isClosedMap)
  · intro h
    rw [hfun]
    exact ψ.symm.isClosedMap.comp (h.comp φ.isClosedMap)

end HodgeAtoms.Stack.StacksBridge
