module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.child1.common_germ_repr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.child1.cross_germ

/-!
# Regular-germ bijections of two coarse pairs agree through the native comparison

New-layer restatement (stacks over any base scheme `B`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `coarsePairNativeComparison_allRegularGerms_conditional` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W` be an integral closed substack of a stack `X` over `B` (Deligne–Mumford, separated and
of finite type over `B`), with two coarse moduli spaces `(M₁, π₁)`, `(M₂, π₂)` and, for each, a
nonempty integral affine scheme `Vₖ` with a representable open immersion `jₖ : h_{Vₖ} ⟶ Mₖ` of
dense range on points. If `eₖ : κ(Vₖ) ≃ RatSec(O_W)` are bijections sending the germ of every
regular function on every nonempty affine open of `Vₖ` to its coarse-pair rational germ, then
`e₂ ∘ φ = e₁` for the native comparison `φ : κ(V₁) ≃ κ(V₂)` of function fields. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.child1"]
theorem coarsePairNativeComparison_allRegularGerms_conditional
    {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (M₁ : AlgSpace.{u}) (π₁ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₁))
    (hc₁ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₁ π₁)
    (V₁ : Scheme.{u}) [AlgebraicGeometry.IsIntegral V₁] (hV₁ : IsAffine V₁ ∧ Nonempty V₁ ∧ AlgebraicGeometry.IsIntegral V₁)
    (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (hj₁ : (@IsOpenImmersion).presheaf j₁)
    (hd₁ : DenseRange (Points.map j₁))
    (e₁ : V₁.functionField ≃
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (he₁ : ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V₁) [IsOpenImmersion i]
      (s : globalFunctions (yoneda.obj U.1)),
      letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      e₁ (V₁.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
        coarsePairSectionToRationalGerm X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ U i
          (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ U i)
          (coarsePairPullback_imageContainment X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ U i
            (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁
              U i)) s)
    (M₂ : AlgSpace.{u}) (π₂ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₂))
    (hc₂ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₂ π₂)
    (V₂ : Scheme.{u}) [AlgebraicGeometry.IsIntegral V₂] (hV₂ : IsAffine V₂ ∧ Nonempty V₂ ∧ AlgebraicGeometry.IsIntegral V₂)
    (j₂ : yoneda.obj V₂ ⟶ M₂.obj) (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (hd₂ : DenseRange (Points.map j₂))
    (e₂ : V₂.functionField ≃
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (he₂ : ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V₂) [IsOpenImmersion i]
      (s : globalFunctions (yoneda.obj U.1)),
      letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      e₂ (V₂.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
        coarsePairSectionToRationalGerm X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ U i
          (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ U i)
          (coarsePairPullback_imageContainment X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ U i
            (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂
              U i)) s)
    (x : V₁.functionField) :
    e₂ ((coarsePairNativeComparison (W.W.toStackOver X) hDM hSep hFT M₁ M₂ π₁ π₂ hc₁ hc₂ V₁ V₂
        j₁ j₂ hj₁ hj₂ hd₁ hd₂).2.2.2.2.val x) = e₁ x := by
  classical
  generalize _hNC : coarsePairNativeComparison (W.W.toStackOver X) hDM hSep hFT M₁ M₂ π₁ π₂
      hc₁ hc₂ V₁ V₂ j₁ j₂ hj₁ hj₂ hd₁ hd₂ = NC
  obtain ⟨eAlg, C, p₁, p₂, Φsub, hμ, hfactC, hp₁open, hp₂open, hdC₁, hdC₂, hΦall⟩ := NC
  letI : Nonempty V₁ := hV₁.2.1
  letI : IsOpenImmersion p₁ := hp₁open
  letI : IsOpenImmersion p₂ := hp₂open
  letI : Nonempty C := hdC₁.nonempty
  letI : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion p₁
  letI : IsDominant p₁ := ⟨hdC₁⟩
  letI : IsDominant p₂ := ⟨hdC₂⟩
  have hΦ : ∀ y : V₁.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (Φsub y) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) y :=
    fun y => hΦall y
  obtain ⟨D, q, hq, s, hg₁, hg₂⟩ := coarsePairCommonGermRepr p₁ p₂ Φsub hΦ x
  letI : IsOpenImmersion q := hq
  have hfact : yoneda.map (q ≫ p₂) ≫ j₂ = yoneda.map (q ≫ p₁) ≫ j₁ ≫ eAlg.hom.hom := by
    calc yoneda.map (q ≫ p₂) ≫ j₂ = yoneda.map q ≫ (yoneda.map p₂ ≫ j₂) := by
          rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map q ≫ (yoneda.map p₁ ≫ j₁ ≫ eAlg.hom.hom) := by rw [hfactC]
      _ = yoneda.map (q ≫ p₁) ≫ j₁ ≫ eAlg.hom.hom := by
          rw [Functor.map_comp]; simp only [Category.assoc]
  show e₂ (Φsub x) = e₁ x
  refine (congrArg e₂ hg₂.symm).trans ((he₂ D (q ≫ p₂) s).trans ?_)
  refine (coarsePairSectionToRationalGerm_eq_of_common X W hDM hSep hFT M₁ π₁ hc₁ V₁ hV₁ j₁
    hj₁ hd₁ M₂ π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ eAlg hμ D (q ≫ p₁) (q ≫ p₂) hfact s).symm.trans ?_
  exact (he₁ D (q ≫ p₁) s).symm.trans (congrArg e₁ hg₁)

end HodgeAtoms.Stack
