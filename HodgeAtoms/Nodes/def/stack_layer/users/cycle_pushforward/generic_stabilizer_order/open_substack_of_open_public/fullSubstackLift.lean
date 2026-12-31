module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Lift a strong transformation `φ : G ⟶ Y` whose objects all satisfy `P` to the full substack
cut out by `P`. -/
def fullSubstackLift {G Y : StackInGroupoids.{u}}
    (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
    (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      P.prop T ((φ.app T).toFunctor.obj w)) :
    StackInGroupoids.Hom G
      ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Y P, hStack⟩ where
  app T := Cat.Hom.ofFunctor ((P.prop T).lift (φ.app T).toFunctor (h T))
  naturality {a b} f := Cat.Hom.isoMk
    (((P.prop b).fullyFaithfulι.whiskeringRight _).preimageIso
      (Cat.Hom.toNatIso (φ.naturality f)))
  naturality_naturality := by
    intro a b f g η
    ext x
    apply (P.prop _).fullyFaithfulι.map_injective
    exact congr_arg (fun α => α.toNatTrans.app x) (φ.naturality_naturality η)
  naturality_id := by
    intro a
    ext x
    apply (P.prop _).fullyFaithfulι.map_injective
    exact congr_arg (fun α => α.toNatTrans.app x) (φ.naturality_id a)
  naturality_comp := by
    intro a b c f g
    ext x
    apply (P.prop _).fullyFaithfulι.map_injective
    exact congr_arg (fun α => α.toNatTrans.app x) (φ.naturality_comp f g)





end HodgeAtoms.Stack.IntegralSubstack
