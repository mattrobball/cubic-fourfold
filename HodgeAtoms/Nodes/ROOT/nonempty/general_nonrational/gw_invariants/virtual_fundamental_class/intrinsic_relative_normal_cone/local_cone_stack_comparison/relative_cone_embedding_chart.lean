module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme chart of the source of a stack morphism with a closed embedding
into a scheme smooth over the target. The isomorphism specifies the factorization
over the target stack. -/
@[blueprint "relative_cone_embedding_chart"]
structure RelativeConeEmbeddingChart {X S : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X S) where
  /-- The chart scheme. -/
  U : Scheme.{u}
  /-- The chart morphism to the source. -/
  toSource : StackInGroupoids.Hom (schemeStack U) X
  /-- The chart is representable and étale. -/
  etale : IsRepresentableWith (HoldsViaSome @Etale) toSource
  /-- The ambient scheme. -/
  P : Scheme.{u}
  /-- The smooth morphism from the ambient scheme to the target. -/
  toTarget : StackInGroupoids.Hom (schemeStack P) S
  /-- The ambient morphism is representable and smooth. -/
  smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget
  /-- The closed embedding of the chart into the ambient scheme. -/
  i : U ⟶ P
  /-- The closed immersion property. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The specified identification of the composites to the target. -/
  overTarget :
    let embedding : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
    let source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := toSource
    let target : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := toTarget
    let morphism : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor := p
    embedding ≫ target ≅ source ≫ morphism

end HodgeAtoms.Stack
