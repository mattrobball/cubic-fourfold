module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle_invertible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_disjoint_unit_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Any inverse-image component of the section divisor other than the unique component through
the section has trivial restricted line bundle, hence its first Chern cap generator vanishes. -/
theorem section_case_firstChernCapGenerator_eq_zero_of_ne_uniqueComponent
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X)
    (q : StackOver.Hom X Y) (s : StackOver.Hom Y X)
    (D : StackEffectiveCartierDivisor X.X hX.1)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
      (locallyFreeSectionZeroSubstack hX.1
          (StackEffectiveCartierDivisor.lineBundle hX.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (W : IntegralClosedSubstack Y)
    (V₀ : IntegralClosedSubstack X)
    (hV₀_uniq : ∀ Z : IntegralClosedSubstack X,
      IsInverseImageComponent q W Z →
      (∃ (S : Scheme.{u}) (_ : IsSpecOfField S)
        (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        Z.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y)) →
      Z = V₀)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent q W Z)
    (hZne : Z ≠ V₀) (m : ℤ) :
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
        (StackEffectiveCartierDivisor.lineBundle hX.1 D)
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv
        (StackEffectiveCartierDivisor.lineBundle hX.1 D)
        (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D)
    firstChernCapGenerator X hX L Z m = 0 := by
  classical
  dsimp only
  let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
      (StackEffectiveCartierDivisor.lineBundle hX.1 D)
  letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv
      (StackEffectiveCartierDivisor.lineBundle hX.1 D)
      (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D)
  letI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.X.toSchPseudofunctor))
      (StackEffectiveCartierDivisor.lineBundle hX.1 D) :=
    StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
  have hdisj : ∀ (k : Type u) [Field k]
      (z : Z.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of k))⟩),
      ¬ (locallyFreeSectionZeroSubstack hX.1
          (StackEffectiveCartierDivisor.lineBundle hX.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)).objects.prop
          ⟨op (Spec (CommRingCat.of k))⟩
          (((ClosedSubstack.inclusionOver X Z.W).left.app
            ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj z) := by
    intro k _ z hzero
    let S : Scheme.{u} := Spec (CommRingCat.of k)
    let x : X.X.toSchPseudofunctor.obj ⟨op S⟩ :=
      ((ClosedSubstack.inclusionOver X Z.W).left.app ⟨op S⟩).toFunctor.obj z
    have hx_prop : Z.W.objects.prop ⟨op S⟩ x := z.property
    obtain ⟨y, ⟨e⟩⟩ := (hD S x).mp hzero
    have : Z.W.objects.IsClosedUnderIsomorphisms := Z.W.isClosedUnderIsomorphisms
    have : (Z.W.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms :=
      Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := Z.W.objects) ⟨op S⟩
    have hsy_prop : Z.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y) :=
      (Z.W.objects.prop ⟨op S⟩).prop_of_iso e.symm hx_prop
    exact hZne (hV₀_uniq Z hZ
      ⟨S, IsSpecOfField.ofSpec (CommRingCat.of k) (Field.toIsField k), y, hsy_prop⟩)
  exact section_case_disjoint_cap_zero X hX
    (StackEffectiveCartierDivisor.lineBundle hX.1 D)
    (StackEffectiveCartierDivisor.canonicalSection hX.1 D) Z m hdisj

end HodgeAtoms.Stack
