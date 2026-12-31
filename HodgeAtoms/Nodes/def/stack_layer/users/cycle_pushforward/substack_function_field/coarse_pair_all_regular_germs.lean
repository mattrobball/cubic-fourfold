module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- In the setting of `coarsePairSectionToRationalGerm` (with `V` integral), there is a unique
bijection `e` from the function field `κ(V)` to the rational sections of the structure sheaf of
`W` such that, for every nonempty affine scheme `U`, every open immersion `i : U ⟶ V` and every
global function `s` on `U`, `e` sends the germ in `κ(V)` of `s` (as a section of `V` over the
image of `i`) to the rational germ of `s` given by `coarsePairSectionToRationalGerm`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs"]
theorem coarsePair_allRegularGerms {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V] :
    ∃! e : V.functionField ≃
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)),
      ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
        (i : U.1 ⟶ V) [IsOpenImmersion i]
        (s : globalFunctions (yoneda.obj U.1)),
        letI : Nonempty U.1 := U.2.2
        letI : Nonempty i.opensRange :=
          Nonempty.map (fun x : U.1 =>
            (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
        e (V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
          coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
            (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
              (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s := by
  obtain ⟨f, hf⟩ :=
    coarsePair_allRegularGerms_exists X W M hDM hSep hFT π hc V hV j hj hd
  have hf_injective :=
    coarsePair_allRegularGerms_mapInjective X W M hDM hSep hFT π hc V hV j hj hd f hf
  have hf_surjective :=
    coarsePair_allRegularGerms_mapSurjective X W M hDM hSep hFT π hc V hV j hj hd f hf
  let e : V.functionField ≃
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)) :=
    Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩
  refine ⟨e, ?_, ?_⟩
  · exact hf
  · intro e' he'
    exact coarsePair_allRegularGerms_unique X W M hDM hSep hFT π hc V hV j hj hd
      e' e he' hf

end HodgeAtoms.Stack
