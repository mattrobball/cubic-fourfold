module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_common_affine_germ
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ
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

/-- A function satisfying the coarse-pair germ rule is injective. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective"]
theorem coarsePair_allRegularGerms_mapInjective {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (e : V.functionField →
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (he : ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V) [IsOpenImmersion i]
      (s : globalFunctions (yoneda.obj U.1)),
      letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      e (V.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom
          (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
        coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s) :
    Function.Injective e := by
  intro f g hfg
  obtain ⟨U, i, hi, s, t, hf, hg⟩ :=
    coarsePair_allRegularGerms_existsCommonAffineGerm (V := V) f g
  letI : IsOpenImmersion i := hi
  letI : Nonempty U.1 := U.2.2
  letI : Nonempty i.opensRange :=
    Nonempty.map (fun x : U.1 =>
      (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
  have hcoarse :
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s =
        coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) t := by
    calc
      _ = e (V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) :=
            (he U i s).symm
      _ = e f := congrArg e hf.symm
      _ = e g := hfg
      _ = e (V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (t.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) := congrArg e hg
      _ = _ := he U i t
  have hst : s = t :=
    coarsePairSectionToRationalGerm_injective X W M hDM hSep hFT π hc V hV j hj hd U i
      (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
      (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) hcoarse
  calc
    f = V.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom
          (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) := hf
    _ = V.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom
          (t.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) := by rw [hst]
    _ = g := hg.symm

end HodgeAtoms.Stack
