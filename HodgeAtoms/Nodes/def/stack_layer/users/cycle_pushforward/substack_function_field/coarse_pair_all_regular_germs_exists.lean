module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists_germ_repr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists_germ_eq_rational_germ_eq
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

/-- For a coarse pair and dense integral affine chart as in `coarsePair_allRegularGerms`, a
function exists that sends every regular germ on an affine open of the chart to the associated
coarse-pair rational germ. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.exists"]
theorem coarsePair_allRegularGerms_exists {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V] :
    ∃ e : V.functionField →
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
  classical
  have hrep : ∀ y : V.functionField,
      ∃ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
        (i : U.1 ⟶ V) (_ : IsOpenImmersion i) (s : globalFunctions (yoneda.obj U.1)),
        letI : Nonempty U.1 := U.2.2
        letI : Nonempty i.opensRange :=
          Nonempty.map (fun x : U.1 =>
            (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
        y = V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) :=
    fun y => coarsePair_allRegularGerms_exists_germRepr hV y
  choose cU cI cIsOpen cS hspec using hrep
  refine ⟨fun y => ?_, ?_⟩
  · letI : IsOpenImmersion (cI y) := cIsOpen y
    letI : Nonempty (cU y).1 := (cU y).2.2
    letI : Nonempty (cI y).opensRange :=
      Nonempty.map (fun x : (cU y).1 =>
        (⟨cI y x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : (cI y).opensRange)) (cU y).2.2
    exact coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd
      (cU y) (cI y)
      (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd (cU y) (cI y))
      (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd (cU y) (cI y)
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd
          (cU y) (cI y)))
      (cS y)
  · intro U i _ s
    letI : Nonempty U.1 := U.2.2
    letI : Nonempty i.opensRange :=
      Nonempty.map (fun x : U.1 =>
        (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
    set y := V.germToFunctionField i.opensRange ((IsOpenImmersion.ΓIsoTop i).hom
      (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) with hy_def
    letI : IsOpenImmersion (cI y) := cIsOpen y
    letI : Nonempty (cU y).1 := (cU y).2.2
    letI : Nonempty (cI y).opensRange :=
      Nonempty.map (fun x : (cU y).1 =>
        (⟨cI y x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : (cI y).opensRange)) (cU y).2.2
    have hgen : V.germToFunctionField (cI y).opensRange
        ((IsOpenImmersion.ΓIsoTop (cI y)).hom
          ((cS y).1 ((yoneda.obj (cU y).1).elementsMk (op (cU y).1) (𝟙 (cU y).1)))) = y :=
      (hspec y).symm
    show coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd
        (cU y) (cI y)
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd (cU y) (cI y))
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd (cU y) (cI y)
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd
            (cU y) (cI y)))
        (cS y) =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s
    exact coarsePair_allRegularGerms_exists_germEqRationalGermEq X W M hDM hSep hFT π hc V hV
      j hj hd (cU y) (cI y) U i (cS y) s (hgen.trans hy_def)

end HodgeAtoms.Stack
