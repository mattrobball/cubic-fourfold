module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `A'` be a smooth atlas of a pseudofunctor `F` on all schemes and `R'` an algebraic space
representing `A'.U ×_F A'.U`, with projections `p₁ = R'.toSource`, `p₂ = R'.toBase` to `h_{A'.U}`.
Let `a : h_W ⟶ F`, `t : h_V ⟶ F` and `R` an algebraic space representing `W ×_F V`. Given
surjective étale `e₁ : W' ⟶ W`, `e₂ : V' ⟶ V` and `s₁ : W' ⟶ A'.U`, `s₂ : V' ⟶ A'.U` with
`a(e₁) ≅ A'.map(s₁)` and `t(e₂) ≅ A'.map(s₂)` in the fibres of `F`, there is a morphism of
presheaves from the fibre product `h_{W'} ×_{s₁, p₁} R' ×_{p₂, s₂} h_{V'}` to `R` which is
representable by schemes, étale and surjective. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_lifted_comparison"]
theorem exists_etale_surjective_lifted_comparison {F : SchPseudofunctor.{u}}
    (A' : SmoothAtlas F) (R' : SpaceRep A'.map A'.map)
    {W V : Scheme.{u}} (a : (schemeStack W).toSchPseudofunctor.StrongTrans F)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) (R : SpaceRep a t)
    {W' V' : Scheme.{u}}
    (e₁ : W' ⟶ W) (he₁ : Etale e₁) (he₁' : Surjective e₁) (s₁ : W' ⟶ A'.U)
    (φ₁ : Nonempty ((a.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ W)) from ⟨⟨e₁⟩⟩) ≅
        (A'.map.app (.mk (op W'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W' ⟶ A'.U)) from ⟨⟨s₁⟩⟩)))
    (e₂ : V' ⟶ V) (he₂ : Etale e₂) (he₂' : Surjective e₂) (s₂ : V' ⟶ A'.U)
    (φ₂ : Nonempty ((t.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V)) from ⟨⟨e₂⟩⟩) ≅
        (A'.map.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A'.U)) from ⟨⟨s₂⟩⟩))) :
    ∃ k : pullback (pullback.snd (yoneda.map s₁) R'.toSource ≫ R'.toBase) (yoneda.map s₂) ⟶
        R.space,
      MorphismProperty.presheaf @Etale k ∧ MorphismProperty.presheaf @Surjective k := by
  obtain ⟨ι⟩ := nonempty_iso_lifted_overlap A'.map R' a t R e₁ s₁ φ₁ e₂ s₂ φ₂
  let j : pullback (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂) ⟶
      R.space :=
    pullback.fst (pullback.fst R.toSource (yoneda.map e₁) ≫ R.toBase) (yoneda.map e₂) ≫
      pullback.fst R.toSource (yoneda.map e₁)
  have key : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsStableUnderComposition], P e₁ → P e₂ → MorphismProperty.presheaf P (ι.hom ≫ j) := by
    intro P _ _ h₁ h₂
    have : (MorphismProperty.presheaf P).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have : (MorphismProperty.presheaf P).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := P)
    have : (MorphismProperty.presheaf P).RespectsIso :=
      MorphismProperty.relative_respectsIso _
    have h₁' : MorphismProperty.presheaf P (yoneda.map e₁) := MorphismProperty.relative_map h₁
    have h₂' : MorphismProperty.presheaf P (yoneda.map e₂) := MorphismProperty.relative_map h₂
    have hj : MorphismProperty.presheaf P j :=
      MorphismProperty.comp_mem _ _ _
        (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip h₂')
        (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip h₁')
    exact (MorphismProperty.RespectsIso.precomp _ ι.hom _ hj)
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact ⟨ι.hom ≫ j, key @Etale he₁ he₂, key @Surjective he₁' he₂'⟩

end HodgeAtoms.Stack.StacksBridge
