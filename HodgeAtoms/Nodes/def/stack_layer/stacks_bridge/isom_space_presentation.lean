module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_lifted_presentation
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Suppose the big fppf site `B` contains the scheme of some smooth atlas `A` of the stack `𝒳`
and an étale presentation of an algebraic space representing `A ×_𝒳 A` (`hA`). Let `T` be a
scheme of `B` and `a, b : h_T ⟶ 𝒳`. Then for every algebraic space `R` representing
`h_T ×_{a, 𝒳, b} h_T`, the Isom space `Isom_T(a, b)` of `R` has an étale presentation by a
scheme of `B`. -/
@[blueprint "def.stack_layer.stacks_bridge.isom_space_presentation"]
theorem exists_etalePresentation_isomSpace_contains (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}}
    (𝒳 : StackOver S)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    {T : Scheme.{u}} (hT : B.Contains T)
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep a b) :
    ∃ π : EtalePresentation R.isomSpace, B.Contains π.U := by
  obtain ⟨A', R', π', -, hπ'⟩ := hA
  obtain ⟨W₁, e₁, s₁, hW₁, he₁, he₁', φ₁⟩ := exists_etale_local_lift_atlas B A' hT a
  obtain ⟨W₂, e₂, s₂, hW₂, he₂, he₂', φ₂⟩ := exists_etale_local_lift_atlas B A' hT b
  obtain ⟨π, hπ⟩ := exists_etalePresentation_of_atlas_lifts B A' R' π' hπ' a b R hW₁ hW₂
    e₁ he₁ he₁' s₁ φ₁ e₂ he₂ he₂' s₂ φ₂
  -- the equalizer inclusion `Isom_T(a, b) ⟶ R.space` is representable by schemes
  let ι := equalizer.ι R.toSource R.toBase
  have hι : yoneda.relativelyRepresentable ι :=
    MorphismProperty.of_isPullback (P := yoneda.relativelyRepresentable)
      (isPullback_equalizer_prod R.toSource R.toBase).flip
      (representableDiagonal_iff_diag.mp (RepresentableDiagonal.yoneda_obj T))
  have hpb := hι.isPullback π.a
  have hmono : Mono (yoneda.map (hι.snd π.a)) := hpb.mono_snd_of_mono
  have : Mono (hι.snd π.a) := yoneda.mono_of_mono_map hmono
  refine ⟨⟨hι.pullback π.a, hι.fst π.a, ⟨?_, ?_⟩⟩, ?_⟩
  · have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    exact MorphismProperty.of_isPullback hpb.flip π.isEtaleAtlas.etale
  · have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    exact MorphismProperty.of_isPullback hpb.flip π.isEtaleAtlas.surjective
  · exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B (hι.snd π.a) hπ

end HodgeAtoms.Stack.StacksBridge
