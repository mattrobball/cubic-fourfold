module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_equiv_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Step of `normalization_from_coarse_affine_birational`: given a representable morphism
`ν : S ⟶ W` that becomes an isomorphism after base change to a dense open subscheme of some
étale surjective scheme atlas of `W`, there exist a dense open substack `j : V ⟶ W` over which
the second projection `S ×_W V ⟶ V` is an equivalence on every fibre. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_equiv"]
theorem normalization_from_coarse_affine_birational_open_equiv {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (S : StackOver B) (sourceWhole : IntegralClosedSubstack S)
    (source_is_whole : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (hrep : IsRepresentableWith (fun _ _ _ => True) ν.left)
    (hbirational :
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        ∃ (U₀ : Scheme.{u}) (ι : U₀ ⟶ U),
          IsOpenImmersion ι ∧ DenseRange ι ∧
          ∃ R : SpaceRep ν.left
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p),
            IsIso R.toBase) :
    ∃ (birationalOpen : StackOver B)
      (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X)),
        dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap ∧
          (letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
            dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology W.W.toStack
          ∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
              dmFiniteTypeProperStacks.points W.W.toStack,
            Continuous f ∧
              (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
                f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
                  dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                    (t.vcomp birationalOpenMap.left) s) ∧
              DenseRange f) ∧
          (∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence) := by
  obtain ⟨U, p, hpEt, hpSurj, U₀, ι, hιOpen, hιDense, R, hRiso⟩ := hbirational
  obtain ⟨birationalOpen, birationalOpenMap, hOpenImmersion, hDensePoints, k, hkEt, hkSurj,
      hfactor⟩ :=
    normalization_from_coarse_affine_birational_open_locus
      X W S ν U p hpEt hpSurj U₀ ι hιOpen hιDense R hRiso
  have hProjection := normalization_from_coarse_affine_birational_open_equiv_descent
    X W S ν hrep U p U₀ ι R hRiso birationalOpen birationalOpenMap k hkEt hkSurj hfactor
  exact ⟨birationalOpen, birationalOpenMap, hOpenImmersion, hDensePoints, hProjection⟩

end HodgeAtoms.Stack.IntegralSubstack
