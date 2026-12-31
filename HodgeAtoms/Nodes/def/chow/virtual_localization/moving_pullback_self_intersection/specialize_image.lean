module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_integral
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_cycle
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_image

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Specializing a class pushed from the centre gives the scheme-theoretic zero fibre
of an integral closure of its image over the punctured line. -/
theorem stackDeformationSpecialization_push_integral_image {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hW : IsSeparatedDMFiniteType W) (hZ : IsSeparatedDMFiniteType Z)
    (hw : IsClosedImmersion w.left) (hpw : IsProperMorphismDMStacks hW hZ w)
    (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hd : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (a : ℤ) (T : {T : IntegralClosedSubstack W //
      T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}) :
    ∃ (I : IntegralClosedSubstack Z) (L : IntegralClosedSubstack D.total),
      (∀ (S : Scheme.{u}) (y : Z.X.toSchPseudofunctor.obj ⟨op S⟩),
        I.W.objects.prop ⟨op S⟩ y ↔
          ∃ x : W.X.toSchPseudofunctor.obj ⟨op S⟩, T.1.W.objects.prop ⟨op S⟩ x ∧
            Nonempty ((w.left.app ⟨op S⟩).toFunctor.obj x ≅ y)) ∧
      L.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) ∧
      (¬ L.W ≤ D.zero) ∧
      L.W.inverseImage (D.zero.openComplement D.total).2.left =
        I.W.inverseImage D.openProjection.left ∧
      (stackDeformationSpecialization_existsUnique D hZ hD ht hp hd a).exists.choose
          (chowProperPushforward K a hW hZ w hpw
            ((rationalChowQuotientComparison W hW a).exists.choose
              (Submodule.Quotient.mk (Finsupp.single T 1)))) =
        closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) hC
          (L.W.inverseImage (D.zero.inclusionOver D.total).left) a := by
  obtain ⟨I, hi, him, hpush⟩ :=
    closedPushforward_integral_image hW hZ w hw hpw T.1 a T.2
  obtain ⟨L, hl, hn, ⟨U, u, v, hu, hv⟩, F, f, hf, hs⟩ :=
    stackDeformationSpecialization_integral D hZ hD hC ht hp hd a T.2.2 I hi
  refine ⟨I, L, him, hl, hn, ?_, ?_⟩
  · exact (closedSubstack_eq_inverseImage_of_isTwoCartesian
      (D.zero.openComplement D.total).2 L.W U v hv).symm.trans
        (closedSubstack_eq_inverseImage_of_isTwoCartesian D.openProjection I.W U u hu)
  · rw [← closedSubstackFundamentalChowClass_eq_quotient_single hW T.1 a T.2, hpush,
      ← stackDeformationSpecialization_eq_choose D hZ hD ht hp hd a]
    have hF :=
      closedSubstack_eq_inverseImage_of_isTwoCartesian (D.zero.inclusionOver D.total) L.W F f hf
    subst F
    exact hs

end HodgeAtoms.Stack
