module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The mixed quotient's map to the base of the torsor is the second projection of the 2-fibre
product defining the mixed quotient. -/
theorem stackActionMixedQuotientToBase_def {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    stackActionMixedQuotientToBase G X A B P =
      StackOver.twoFibreProductSnd (stackActionQuotientForget G X A)
        (Classical.choose (torsor_classifyingMap_exists G.X B P)) := by
  rfl

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
/-- One classifying map `c : B → BG` of the torsor `P` serves for every mixed quotient: the mixed
quotient `[X ×^G P]` is the 2-fibre product of the forgetful map `[X/G] → BG` with `c`, and its
base map is the second projection. -/
theorem stackActionMixedQuotientToBase_classifies {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    ∃ c : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
        (quotientStackOver G.X (Over.mk (𝟙 S))),
      Nonempty ((c.left.app ⟨Opposite.op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj
              ⟨Opposite.op B.left⟩ from SliceExtension.mk B.hom P)) ∧
      ∀ (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val),
        ∃ _ : stackActionMixedQuotient G X A B P =
            StackOver.twoFibreProduct (stackActionQuotientForget G X A) c,
          stackActionMixedQuotientToBase G X A B P ≍
            StackOver.twoFibreProductSnd (stackActionQuotientForget G X A) c :=
  ⟨_, Classical.choose_spec (torsor_classifyingMap_exists G.X B P),
    fun X A => ⟨rfl, heq_of_eq (stackActionMixedQuotientToBase_def G X A B P)⟩⟩

end HodgeAtoms.Stack
