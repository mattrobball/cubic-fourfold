module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism_public.fixedFullObstructionWeightZeroMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_differentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.absorb
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.closed_cohomology
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_projector
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.moving_retraction
import HodgeAtoms.Nodes.Concepts.fixed_underlying_pullback
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

/-!
# Cohomology of the weight-zero obstruction morphism of a fixed component

If the conormal differential of a fixed component identifies the conormal sheaf with the moving part
of the restricted differentials, the weight-zero part of the restricted obstruction morphism is an
isomorphism on `H⁰` and an epimorphism on `H⁻¹`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

/-- Suppose the conormal differential of the component identifies the conormal sheaf with the moving
part of the restricted differentials of `X`. Then the weight-zero part of the restricted obstruction
morphism is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`. -/
theorem fixedMorphism_cohomology_of_moving (R : D.RestrictedLinearization)
    (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
    (cell : (D.fixedInclusion.left ≫ D.space.toStackOver.toBase :
        D.fixedStack.X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      D.fixedStack.toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
    (n : D.DifferentialsLinearization) (hn : R.squares.IsRestrictedDifferentials n)
    (qn : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing D.fixedStack.X.toSchPseudofunctor))
      D.restrictedDifferentials)
    (u : dmConormalModule D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1 ≅
      moduleMovingSubsheaf r D.inclusion.stack D.fixedStack_isDM.1 D.restrictedDifferentials qn n)
    (hu : u.hom ≫ moduleMovingSubsheafInclusion r D.inclusion.stack D.fixedStack_isDM.1
        D.restrictedDifferentials qn n =
      dmConormalDifferential D.fixedStack_isDM.1 D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))) D.fixedInclusion.left
        D.space.toStackOver.toBase) :
    let hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    let φ₀ := fixedFullObstructionWeightZeroMorphism (f := D.space.toStackOver.toBase)
      (g := D.fixedStack.toBase) (hX := D.space.isDM.1) (hF := D.fixedStack_isDM.1)
      (hS := hS) (hB := hS) D.fixedInclusion.left
      (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) cell
      D.theory.underlying.presentation D.cotangent D.theory.underlying.morphism
      (mkSplitTorusWeightSummandsObjData r D.inclusion.stack D.fixedStack_isDM.1
        D.restrictedComplex R.descent)
    IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀) := by
  intro hS φ₀
  let W := mkSplitTorusWeightSummandsObjData r D.inclusion.stack D.fixedStack_isDM.1
    D.restrictedComplex R.descent
  obtain ⟨-, s, hs, -⟩ := movingSubsheaf_retraction r D.inclusion.stack D.fixedStack_isDM.1
    D.restrictedDifferentials qn n _ u hu
  have hW : (W.split 1).r ≫ (W.split 1).i = derivedWeightProjector r D.inclusion.stack
      D.fixedStack_isDM.1 D.restrictedComplex R.descent 1 := W.split_r_i 1
  refine closed_summand_cohomology D.space.toStackOver D.fixedStack D.space.isDM.1
    D.fixedStack_isDM.1 D.fixedInclusion.left hi _ cell D.theory.underlying.presentation D.cotangent
    D.theory.underlying.morphism D.fixedUnderlyingPullback_homology_iso_epi.1
    D.fixedUnderlyingPullback_homology_iso_epi.2 (W.split 1) ?_ s hs fun w hw => ?_
  · rw [hW]
    exact D.fixedFullComposite_projector_absorb R cell
  · rw [hW]
    exact D.moving_comp_projector R n hn qn _ u hu w hw

end HodgeAtoms.EquivariantFixedComponentData
