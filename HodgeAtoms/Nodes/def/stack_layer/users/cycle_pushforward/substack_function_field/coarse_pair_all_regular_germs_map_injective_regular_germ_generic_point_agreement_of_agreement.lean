module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import Mathlib.AlgebraicGeometry.Stalk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_generic_point_agreement_of_agreement_exists_etale_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_generic_point_agreement_of_agreement_eval_agreement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the pullbacks of two global functions on `U` along every étale object over a dense open
subset of `|W|` agree after sheafification, then the two functions agree at the generic point
of `U`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.generic_point_agreement_of_agreement"]
theorem coarsePairSectionToRationalGerm_genericPointAgreement_of_agreement
    {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i] [AlgebraicGeometry.IsIntegral U.1]
    (hOpenDense : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)))
    (hRange : ∀ (hJ : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j))
      (S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩)
      (T : Scheme.{u}) (g : yoneda.obj T ⟶ S.1.V.obj),
      Set.range (𝟙 T) ⊆
        Set.range (hJ.rep.snd (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
          (S.1.v.vcomp π))))
    (f g : globalFunctions (yoneda.obj U.1))
    (B : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s})
    (hB : B.1 ⊆ coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j))
    (hagree : ∀ (W' : denseOpenEtaleSubcategory W.W.toStack B)
      (φ : W'.1.V.obj ⟶ yoneda.obj U.1),
      φ ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := W'.1.V.obj) (Y := M.obj) (W'.1.v.vcomp π) →
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ f) =
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ g)) :
    globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U.1 (genericPoint ↥U.1))) f =
      globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U.1 (genericPoint ↥U.1))) g := by
  obtain ⟨W', φ, T, x, t₀, u, hcompat, hx, hu⟩ :=
    coarsePairSectionToRationalGerm_genericPointAgreement_existsEtalePoint X W M hDM hSep hFT
      π hc V hV j hj hd U i hOpenDense hRange B hB
  exact coarsePairSectionToRationalGerm_genericPointAgreement_evalAgreement X W hDM U f g B W' φ
    T x t₀ u hx hu (hagree W' φ hcompat)

end HodgeAtoms.Stack
