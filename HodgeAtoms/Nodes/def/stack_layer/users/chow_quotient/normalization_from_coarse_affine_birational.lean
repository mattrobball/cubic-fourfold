module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_field
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_equiv
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datumChild1

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Given a representable morphism `ν : S ⟶ W` of integral Deligne–Mumford stacks over a separated,
quasi-compact, locally Noetherian base scheme `B` that becomes an isomorphism after base change to
a dense open subscheme of some étale surjective scheme atlas of `W`, there exist a dense open
substack `j : V ⟶ W` over which the second projection `S ×_W V ⟶ V` is an equivalence on every
fibre and a ring isomorphism `κ(W) ≃+* κ(S)` that is pullback along that projection on the selected
dense affine opens. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational"]
theorem normalization_from_coarse_affine_birational {B : Scheme.{u}} [B.IsSeparated]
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
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence) ∧
          ∃ fieldIso : substackFunctionField X W ≃+* substackFunctionField S sourceWhole,
            normalizationFieldPullback X W S sourceWhole ν birationalOpen birationalOpenMap fieldIso := by
  obtain ⟨birationalOpen, birationalOpenMap, birationalOpenImmersion, birationalDense,
    birationalProjectionEquivalence⟩ :=
    normalization_from_coarse_affine_birational_open_equiv X W S sourceWhole source_is_whole ν hrep
      hbirational
  obtain ⟨fieldIso, fieldIso_pullback⟩ :=
    normalization_from_coarse_affine_birational_field X W S sourceWhole source_is_whole ν
      birationalOpen birationalOpenMap birationalOpenImmersion birationalDense
      birationalProjectionEquivalence
  exact ⟨birationalOpen, birationalOpenMap, birationalOpenImmersion, birationalDense,
    birationalProjectionEquivalence, fieldIso, fieldIso_pullback⟩

end HodgeAtoms.Stack.IntegralSubstack
