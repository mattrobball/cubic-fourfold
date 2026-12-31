module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Transition

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w u' v'

variable {C : Type u} [Category.{v} C]

/-- Objects and restriction maps of a proposed zero section. Coherence follows
when these data are identified with the unit of a linear Picard stack. -/
structure PicardZeroData (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) where
  obj (X : LocallyDiscrete Cᵒᵖ) : P.obj X
  res {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) : obj Y ≅ (P.map f).toFunctor.obj (obj X)

/-- The unit data of the given additive diagram. -/
def PicardZeroData.ofDiagram (D : PicardStackDiagram.{u, v, u', v'} Cᵒᵖ)
    (T : D.Transition) : PicardZeroData D.diagram where
  obj X := (D.monoidal X).tensorUnit
  res f := @Functor.Monoidal.εIso _ _ (D.monoidal _) _ _ (D.monoidal _)
    (D.diagram.map f).toFunctor (T f)

/-- A single family of unit isomorphisms commuting with every restriction. -/
def MatchesPicardZero {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{w}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (L : StructureSheafLinearPicardStack J O P) (Z : PicardZeroData P) : Prop :=
  ∃ i : ∀ X : LocallyDiscrete Cᵒᵖ,
      (L.monoidal X.as.unop).tensorUnit ≅ Z.obj X,
    ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (@Functor.Monoidal.εIso _ _ (L.monoidal X.as.unop) _ _ (L.monoidal Y.as.unop)
        (P.map f).toFunctor (L.restrictionMonoidal f)).hom ≫
          (P.map f).toFunctor.map (i X).hom = (i Y).hom ≫ (Z.res f).hom

end HodgeAtoms.Stack
