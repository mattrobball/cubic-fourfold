module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_target_levels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_source_levels
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u


/-- The strictly simplicial levels of a smooth scheme atlas and of its pullback along
a representable morphism have algebraic-space representatives. -/
@[blueprint "relative_cech_levels_algebraic_space"]
theorem relativeCechLevelsAlgebraicSpace {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) :
    (∃ A : AlgSpace.{u}, Nonempty (Bicategory.Equivalence ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj A)))) ∧
    (∃ B : AlgSpace.{u}, Nonempty (Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)))) := by
  obtain ⟨XT, -, pXT, B, -, pB, -, -, h⟩ := relativeCechSourceLevels hS f hf a n
  exact ⟨⟨⟨pullback pXT pB, isAlgebraicSpace_pullback pXT pB XT.property B.property
      (AlgSpace.ofScheme.obj a.U).property⟩, h⟩, relativeCechTargetLevels hS a n⟩

end HodgeAtoms.Stack
