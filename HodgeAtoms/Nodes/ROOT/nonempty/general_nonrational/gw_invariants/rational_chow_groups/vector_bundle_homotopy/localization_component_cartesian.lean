module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- When the integral closed substack `W` of the open complement is the whole scheme-theoretic
inverse image of `W̄`, there is a morphism `r : W ⟶ W̄` over the base and the square exhibiting
`W` as `W̄ ×_X U` is 2-Cartesian: both inclusions are full-subcategory inclusions, so the fibre
product is computed objectwise by the inverse-image property. -/
@[blueprint "localization_component_cartesian"]
theorem localizationComponentCartesian
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (hEq : W.W = Wbar.W.inverseImage (Z₀.openComplement X).2.left) :
    ∃ r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X),
      Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left (Z₀.openComplement X).2.left
        r.left (W.W.inclusionOver (Z₀.openComplement X).1).left) := by
  haveI : Wbar.W.objects.IsClosedUnderMapObj := Wbar.W.isClosedUnderMapObj
  haveI : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  -- The composite `W → U → X` lands in `Wbar` objectwise, by `hEq`.
  have hprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : W.W.toStack.toSchPseudofunctor.obj T),
      Wbar.W.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp W.W.objects.ι
          (Z₀.openComplement X).2.left).app T).toFunctor.obj w) := by
    intro T w
    have heqObj : W.W.objects = (Wbar.W.inverseImage (Z₀.openComplement X).2.left).objects :=
      congrArg ClosedSubstack.objects hEq
    have hmem : (Wbar.W.inverseImage (Z₀.openComplement X).2.left).objects.prop T w.obj := by
      rw [← heqObj]
      exact w.property
    exact (Wbar.W.mem_inverseImage_iff (Z₀.openComplement X).2.left T w.obj).mp hmem
  -- The lift of `W → U → X` to `Wbar`, as a strong transformation.
  let rStrong : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.W.toStack Wbar.W.toStack :=
    IntegralSubstack.fullSubstackLift Wbar.W.objects Wbar.W.isStack
      (Pseudofunctor.StrongTrans.vcomp W.W.objects.ι (Z₀.openComplement X).2.left) hprop
  -- Its composite with the inclusion of `Wbar` is the composite `W → U → X`, on the nose.
  have hcompgen : ∀ {G Y : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}}
      (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
      (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (φ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom G Y)
      (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
        P.prop T ((φ.app T).toFunctor.obj w)),
      Pseudofunctor.StrongTrans.vcomp (IntegralSubstack.fullSubstackLift P hStack φ h) P.ι = φ := by
    intro G Y P _ hStack φ h
    cases φ with | mk app nat nn ni nc =>
    simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
      Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    simp
    change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
    exact Category.comp_id _
  have hcomp : Pseudofunctor.StrongTrans.vcomp rStrong Wbar.W.objects.ι =
      Pseudofunctor.StrongTrans.vcomp W.W.objects.ι (Z₀.openComplement X).2.left :=
    hcompgen Wbar.W.objects Wbar.W.isStack _ hprop
  -- Package it as a morphism over the base.
  let rOver : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1)
      (Wbar.W.toStackOver X) :=
    StackOver.Hom.mk' rStrong (by
      intro T x
      exact (Z₀.openComplement X).2.str_app T x.obj)
  have heq : rOver.left ≫ (Wbar.W.inclusionOver X).left =
      (W.W.inclusionOver (Z₀.openComplement X).1).left ≫ (Z₀.openComplement X).2.left :=
    hcomp
  refine ⟨rOver, ⟨TwoCartesianSquareAt.mk {
    isGroupoidValued_source := fun T => Wbar.W.toStack.isGroupoid_obj _
    isGroupoidValued_target := fun T => X.X.isGroupoid_obj _
    isGroupoidValued_base := fun T => (Z₀.openComplement X).1.X.isGroupoid_obj _
    apex := (W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor
    fst := rOver.left
    snd := (W.W.inclusionOver (Z₀.openComplement X).1).left
    comm := eqToIso heq
    isEquivalence := by
      intro b
      -- The filling isomorphism of the square is the identity morphism in each fibre.
      have hiso : ∀ x : ↑((W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor.obj ⟨b⟩),
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso heq) ⟨b⟩)).hom.app x =
            𝟙 _ := by
        intro x
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        unfold eqToIso
        rw [Pseudofunctor.StrongTrans.eqToHom_as_app]
        exact eqToHom_refl (((Z₀.openComplement X).2.left.app ⟨b⟩).toFunctor.obj x.obj) rfl
      refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
      · -- Faithful: a morphism in `W` is determined by its underlying morphism in `U`.
        intro x y φ ψ h
        apply ObjectProperty.hom_ext
        exact congrArg (fun m => m.snd) h
      · -- Full: a morphism in the pullback is determined by its `U`-component, and the
        -- `Wbar`-component is then forced by the pullback commutativity.
        intro x y m
        refine ⟨ObjectProperty.homMk m.snd, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          have hm : ((Wbar.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map m.fst ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso heq) ⟨b⟩)).hom.app y =
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso heq) ⟨b⟩)).hom.app x ≫
                ((Z₀.openComplement X).2.left.app ⟨b⟩).toFunctor.map m.snd := m.w
          rw [hiso x, hiso y] at hm
          exact ((Category.comp_id _).symm.trans (hm.trans (Category.id_comp _))).symm
        · rfl
      · -- Essentially surjective: an object of the pullback is an object of `U` whose
        -- image in `X` lies in `Wbar`, hence an object of `W` by `hEq`.
        intro z
        haveI : (Wbar.W.objects.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
          Wbar.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
        have hmem : W.W.objects.prop ⟨b⟩ z.snd := by
          have heqObj : W.W.objects =
              (Wbar.W.inverseImage (Z₀.openComplement X).2.left).objects :=
            congrArg ClosedSubstack.objects hEq
          rw [heqObj]
          exact (Wbar.W.mem_inverseImage_iff (Z₀.openComplement X).2.left ⟨b⟩ z.snd).mpr
            ((Wbar.W.objects.prop ⟨b⟩).prop_of_iso z.iso z.fst.property)
        refine ⟨⟨z.snd, hmem⟩, ⟨?_⟩⟩
        refine Limits.CategoricalPullback.mkIso
          (ObjectProperty.isoMk (Wbar.W.objects.prop ⟨b⟩) z.iso.symm) (Iso.refl _) ?_
        have hw : ((Wbar.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
              (ObjectProperty.homMk
                (X := ⟨((Z₀.openComplement X).2.left.app ⟨b⟩).toFunctor.obj z.snd,
                  (Wbar.W.objects.prop ⟨b⟩).prop_of_iso z.iso z.fst.property⟩)
                (Y := z.fst) z.iso.inv) ≫ z.iso.hom =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso heq) ⟨b⟩)).hom.app
                ⟨z.snd, hmem⟩ ≫
              ((Z₀.openComplement X).2.left.app ⟨b⟩).toFunctor.map (𝟙 z.snd) := by
          rw [hiso ⟨z.snd, hmem⟩,
            show ((Wbar.W.inclusionOver X).left.app ⟨b⟩).toFunctor.map
                  (ObjectProperty.homMk
                    (X := ⟨((Z₀.openComplement X).2.left.app ⟨b⟩).toFunctor.obj z.snd,
                      (Wbar.W.objects.prop ⟨b⟩).prop_of_iso z.iso z.fst.property⟩)
                    (Y := z.fst) z.iso.inv) = z.iso.inv from rfl]
          exact (Iso.inv_hom_id z.iso).trans
            ((CategoryTheory.Functor.map_id _ _).symm.trans (Category.id_comp _).symm)
        exact hw
  } rfl HEq.rfl HEq.rfl⟩⟩

end HodgeAtoms.Stack
