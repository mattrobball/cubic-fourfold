module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_shrink
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_components
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CoarsePairSurjectivityHelpers

variable {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]

private theorem coarsePair_allRegularGerms_existsRepresentative
    (Z : StackInGroupoids)
    (F : SheafOfModules (structureSheaf Z.toSchPseudofunctor))
    (y : rationalSection Z F) :
    ∃ r : rationalSectionRepresentative Z F,
      y = rationalSection.mk r := by
  refine rationalSection.inductionOn y ?_
  intro r
  exact ⟨r, rfl⟩

private theorem coarsePair_allRegularGerms_representative_coarseGerm
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor))) :
    ∃ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V) (hi : IsOpenImmersion i)
      (s : globalFunctions (yoneda.obj U.1)),
      letI : IsOpenImmersion i := hi
      rationalSection.mk r =
        coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s := by
  classical
  obtain ⟨U, i, hi, hsub⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeShrink X W M hDM hSep hFT π hc
      V hV j hj hd r
  letI : IsOpenImmersion i := hi
  obtain ⟨s, hs⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent X W M hDM hSep hFT π hc
      V hV j hj hd r U i hsub
  refine ⟨U, i, hi, s, ?_⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hAU := coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i
  refine coarsePair_allRegularGerms_mapSurjective_representativeComponents X W M hDM hSep hFT
    π hc V hV j hj hd r U i s hAU
    (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i hAU)
    ⟨r.1.1 ∩ coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j),
      r.1.2.1.inter hAU.1, r.1.2.2.inter_of_isOpen_left hAU.2 r.1.2.1⟩
    (fun _ hx => hx) ?_
  intro S φ hφ
  exact hs ⟨S.unop.1, fun T g t => (S.unop.2 T g t).2⟩ φ hφ

variable (e : V.functionField →
    rationalSection W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))

private theorem coarsePair_allRegularGerms_regularGermInRange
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
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s)
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) (hi : IsOpenImmersion i)
    (s : globalFunctions (yoneda.obj U.1)) :
    ∃ x : V.functionField,
      e x = coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s := by
  letI : IsOpenImmersion i := hi
  letI : Nonempty U.1 := U.2.2
  letI : Nonempty i.opensRange :=
    Nonempty.map (fun x : U.1 =>
      (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
  refine ⟨V.germToFunctionField i.opensRange
    ((IsOpenImmersion.ΓIsoTop i).hom
      (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))), ?_⟩
  exact he U i s

end CoarsePairSurjectivityHelpers

/-- A function satisfying the coarse-pair germ rule is surjective. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective"]
theorem coarsePair_allRegularGerms_mapSurjective {B : Scheme.{u}} (X : StackOver B)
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
    Function.Surjective e := by
  classical
  intro y
  obtain ⟨r, hyr⟩ :=
    coarsePair_allRegularGerms_existsRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)) y
  obtain ⟨U, i, hi, s, hrep⟩ :=
    coarsePair_allRegularGerms_representative_coarseGerm X W M hDM hSep hFT π hc
      V hV j hj hd r
  obtain ⟨x, hx⟩ :=
    coarsePair_allRegularGerms_regularGermInRange X W M hDM hSep hFT π hc V hV j hj hd
      e he U i hi s
  refine ⟨x, ?_⟩
  rw [hyr, hrep]
  exact hx

end HodgeAtoms.Stack
