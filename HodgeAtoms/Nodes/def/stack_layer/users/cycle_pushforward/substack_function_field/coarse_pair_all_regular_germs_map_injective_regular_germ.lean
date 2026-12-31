module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_generic_point_agreement_of_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_global_functions_eq_of_generic_point_agreement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The coarse-pair rational germ map is injective on regular functions on a fixed affine open. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ"]
theorem coarsePairSectionToRationalGerm_injective {B : Scheme.{u}} (X : StackOver B)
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
    (i : U.1 ⟶ V) [IsOpenImmersion i]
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
          (S.1.v.vcomp π)))) :
    Function.Injective
      (coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange) := by
  intro f g hfg
  obtain ⟨B, hB, hagree⟩ :=
    coarsePairSectionToRationalGerm_germAgreement_of_eq X W M hDM hSep hFT π hc V hV j hj hd
      U i hOpenDense hRange f g hfg
  letI : IsIntegral V := hV.2.2
  letI : Nonempty U.1 := U.2.2
  letI : IsIntegral U.1 := isIntegral_of_isOpenImmersion i
  have hgen :=
    coarsePairSectionToRationalGerm_genericPointAgreement_of_agreement X W M hDM hSep hFT π hc
      V hV j hj hd U i hOpenDense hRange f g B hB hagree
  exact globalFunctions_eq_of_genericPointAgreement f g hgen

end HodgeAtoms.Stack
