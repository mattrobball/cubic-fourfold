module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm

/-!
# The function field of an integral closed substack does not depend on the choices

New-layer restatement (stacks over any base scheme `B`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `substackFunctionField_canonicalCFieldComparison` (stated there
over `Spec ℂ` at universe 0 with a `ℂ`-algebra isomorphism; nothing in it uses the complex
numbers). The comparison of function fields is a ring isomorphism, as in the landed
`coarsePairNativeComparison`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W` be an integral closed substack of a stack `X` over `B` (Deligne–Mumford, separated and
of finite type over `B`), with two coarse moduli spaces `(M₁, π₁)`, `(M₂, π₂)` and, for each, a
nonempty integral affine scheme `Vₖ` with a representable open immersion `jₖ : h_{Vₖ} ⟶ Mₖ` of
dense range on points. Then there are an isomorphism `e : M₁ ≅ M₂` with `e ∘ π₁ ≅ π₂`, a scheme
`C` with open immersions `pₖ : C ⟶ Vₖ` of dense range and `j₂ ∘ p₂ = e ∘ j₁ ∘ p₁`, and a ring
isomorphism `φ : κ(V₁) ≃ κ(V₂)` with `p₂^* (φ x) = p₁^* x`, together with bijections
`eₖ : κ(Vₖ) ≃ RatSec(O_W)` sending the germ of every regular function on every nonempty affine open
of `Vₖ` to its coarse-pair rational germ, such that `e₂ ∘ φ = e₁`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.choice_independence"]
theorem substackFunctionField_canonicalCFieldComparison {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M₁ M₂ : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π₁ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₁))
    (π₂ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₂))
    (hCoarse₁ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₁ π₁)
    (hCoarse₂ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₂ π₂)
    (V₁ V₂ : Scheme.{u}) [AlgebraicGeometry.IsIntegral V₁] [AlgebraicGeometry.IsIntegral V₂]
    (hV₁ : IsAffine V₁ ∧ Nonempty V₁ ∧ AlgebraicGeometry.IsIntegral V₁)
    (hV₂ : IsAffine V₂ ∧ Nonempty V₂ ∧ AlgebraicGeometry.IsIntegral V₂)
    (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (j₂ : yoneda.obj V₂ ⟶ M₂.obj)
    (hj₁ : (@IsOpenImmersion).presheaf j₁) (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (hd₁ : DenseRange (Points.map j₁)) (hd₂ : DenseRange (Points.map j₂)) :
    Nonempty (
      Σ (e : M₁ ≅ M₂), Σ (C : Scheme.{u}), Σ (p₁ : C ⟶ V₁), Σ (p₂ : C ⟶ V₂),
        {φ : V₁.functionField ≃+* V₂.functionField //
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) π₂) ∧
          yoneda.map p₂ ≫ j₂ = yoneda.map p₁ ≫ j₁ ≫ e.hom.hom ∧
          IsOpenImmersion p₁ ∧ IsOpenImmersion p₂ ∧
          DenseRange p₁ ∧ DenseRange p₂ ∧
          (∀ [_hC : AlgebraicGeometry.IsIntegral C] [_hdom₁ : IsDominant p₁] [_hdom₂ : IsDominant p₂]
            (x : V₁.functionField),
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (φ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x) ∧
          Nonempty (Σ e₁ : V₁.functionField ≃
              rationalSection W.W.toStack
                (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)),
            Σ e₂ : V₂.functionField ≃
              rationalSection W.W.toStack
                (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)),
              { _normalization : ((∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
                (i : U.1 ⟶ V₁) [IsOpenImmersion i] (s : globalFunctions (yoneda.obj U.1)),
                letI : Nonempty U.1 := U.2.2
                letI : Nonempty i.opensRange :=
                  Nonempty.map (fun x : U.1 =>
                    (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
                e₁ (V₁.germToFunctionField i.opensRange
                  ((IsOpenImmersion.ΓIsoTop i).hom
                    (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
                  coarsePairSectionToRationalGerm X W M₁ hDM hSep hFT π₁ hCoarse₁ V₁ hV₁ j₁ hj₁
                    hd₁ U i
                    (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hCoarse₁ V₁ hV₁ j₁
                      hj₁ hd₁ U i)
                    (coarsePairPullback_imageContainment X W M₁ hDM hSep hFT π₁ hCoarse₁ V₁ hV₁
                      j₁ hj₁ hd₁ U i
                      (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hCoarse₁ V₁ hV₁
                        j₁ hj₁ hd₁ U i)) s) ∧
              (∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
                (i : U.1 ⟶ V₂) [IsOpenImmersion i] (s : globalFunctions (yoneda.obj U.1)),
                letI : Nonempty U.1 := U.2.2
                letI : Nonempty i.opensRange :=
                  Nonempty.map (fun x : U.1 =>
                    (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
                e₂ (V₂.germToFunctionField i.opensRange
                  ((IsOpenImmersion.ΓIsoTop i).hom
                    (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
                  coarsePairSectionToRationalGerm X W M₂ hDM hSep hFT π₂ hCoarse₂ V₂ hV₂ j₂ hj₂
                    hd₂ U i
                    (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hCoarse₂ V₂ hV₂ j₂
                      hj₂ hd₂ U i)
                    (coarsePairPullback_imageContainment X W M₂ hDM hSep hFT π₂ hCoarse₂ V₂ hV₂
                      j₂ hj₂ hd₂ U i
                      (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hCoarse₂ V₂ hV₂
                        j₂ hj₂ hd₂ U i)) s) ∧
              ∀ x, e₂ (φ x) = e₁ x) // True})}) := by
  let comparison := coarsePairNativeComparison (W.W.toStackOver X) hDM hSep hFT M₁ M₂ π₁ π₂
    hCoarse₁ hCoarse₂ V₁ V₂ j₁ j₂ hj₁ hj₂ hd₁ hd₂
  let φ := comparison.2.2.2.2.1
  obtain ⟨e₁, he₁, _⟩ := coarsePair_allRegularGerms X W M₁ hDM hSep hFT π₁ hCoarse₁ V₁ hV₁ j₁ hj₁ hd₁
  obtain ⟨e₂, he₂, _⟩ := coarsePair_allRegularGerms X W M₂ hDM hSep hFT π₂ hCoarse₂ V₂ hV₂ j₂ hj₂ hd₂
  have hcompat := coarsePairNativeComparison_allRegularGerms_conditional X W hDM hSep hFT
    M₁ π₁ hCoarse₁ V₁ hV₁ j₁ hj₁ hd₁ e₁ he₁
    M₂ π₂ hCoarse₂ V₂ hV₂ j₂ hj₂ hd₂ e₂ he₂
  have hcompat' : ∀ x, e₂ (φ x) = e₁ x := hcompat
  rcases comparison.2.2.2.2.2 with ⟨hmod, hcomm, hopen₁, hopen₂, hdense₁, hdense₂, hfield⟩
  refine ⟨⟨comparison.1, comparison.2.1, comparison.2.2.1, comparison.2.2.2.1,
    ⟨φ, ?_⟩⟩⟩
  exact ⟨hmod, hcomm, hopen₁, hopen₂, hdense₁, hdense₂, hfield,
    ⟨e₁, e₂, ⟨⟨he₁, he₂, hcompat'⟩, trivial⟩⟩⟩

end HodgeAtoms.Stack
