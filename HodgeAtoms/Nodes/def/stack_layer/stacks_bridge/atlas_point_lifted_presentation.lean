module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `A'` be a smooth atlas of a pseudofunctor `F` on all schemes, with an étale presentation
`π'` of an algebraic space `R'` representing `A'.U ×_F A'.U`, with `π'.U` in the big fppf site
`B`. Let `W`, `V` be schemes with `a : h_W ⟶ F`, `t : h_V ⟶ F`, and `R` an algebraic
space representing `W ×_F V`. Suppose both points lift through the atlas étale-locally by schemes
of `B`: surjective étale `e₁ : W' ⟶ W`, `e₂ : V' ⟶ V` with `W'`, `V'` in `B`, and
`s₁ : W' ⟶ A'.U`, `s₂ : V' ⟶ A'.U` with the restrictions of `a` along `e₁` and of `t` along `e₂`
isomorphic in the fibres of `F` to the images of `s₁`, `s₂` under the atlas map. Then `R` has an
étale presentation by a scheme of `B` (for instance
`W' ×_{A'.U} π'.U ×_{A'.U} V'`, which maps étale and surjectively onto `R`). -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_lifted_presentation"]
theorem exists_etalePresentation_of_atlas_lifts (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {F : SchPseudofunctor.{u}}
    (A' : SmoothAtlas F) (R' : SpaceRep A'.map A'.map) (π' : EtalePresentation R'.space)
    (hπ' : B.Contains π'.U)
    {W V : Scheme.{u}} (a : (schemeStack W).toSchPseudofunctor.StrongTrans F)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) (R : SpaceRep a t)
    {W' V' : Scheme.{u}} (hW' : B.Contains W') (hV' : B.Contains V')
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
    ∃ π : EtalePresentation R.space, B.Contains π.U := by
  obtain ⟨k, hke, hks⟩ := exists_etale_surjective_lifted_comparison A' R' a t R
    e₁ he₁ he₁' s₁ φ₁ e₂ he₂ he₂' s₂ φ₂
  obtain ⟨Y, y, hY, hye, hys⟩ :=
    exists_chart_lifted_overlap B R'.toSource R'.toBase π' s₁ s₂ hπ' hW' hV'
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  exact ⟨⟨Y, y ≫ k, ⟨MorphismProperty.comp_mem _ _ _ hye hke,
    MorphismProperty.comp_mem _ _ _ hys hks⟩⟩, hY⟩


end HodgeAtoms.Stack.StacksBridge
