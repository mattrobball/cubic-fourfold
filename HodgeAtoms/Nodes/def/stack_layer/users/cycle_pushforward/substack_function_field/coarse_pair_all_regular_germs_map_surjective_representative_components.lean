module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Component criterion for equality with a coarse-pair rational germ: in the coarse-pair
setting, if a representative `r` of a rational section of `O_W` and a global function `s`
on a nonempty affine open `U` of `V` have equal components (the component of `r` against
the sheafified pullback of `s`) on every étale object over a dense open contained in both
domains, then the germ of `r` is the coarse-pair rational germ of `s`. This reads off the
representative used in the definition of `coarsePairSectionToRationalGerm`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_components"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeComponents {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (s : globalFunctions (yoneda.obj U.1))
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
    (Bd : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s})
    (hBd : Bd.1 ⊆ r.1.1 ∩
      coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j))
    (hcomp : (letI : Category (denseOpenEtaleSubcategory W.W.toStack r.1) :=
          ObjectProperty.FullSubcategory.category _
        ∀ (S : (denseOpenEtaleSubcategory W.W.toStack Bd)ᵒᵖ)
          (φ : S.unop.1.V.obj ⟶ yoneda.obj U.1),
          φ ≫ (yoneda.map i ≫ j) =
            homOfStrongTrans (X := S.unop.1.V.obj) (Y := M.obj) (S.unop.1.v.vcomp π) →
          r.2.1 (op ⟨S.unop.1, fun T g t => (hBd (S.unop.2 T g t)).1⟩) =
            (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
              (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op S.unop.1) (globalFunctionsMap φ s))) :
    rationalSection.mk r =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange s :=
  coarsePairSectionToRationalGerm_mk_eq_of_agreement X W M hDM hSep hFT π hc V hV j hj hd U i
    hOpenDense hRange s r Bd hBd hcomp

end HodgeAtoms.Stack
