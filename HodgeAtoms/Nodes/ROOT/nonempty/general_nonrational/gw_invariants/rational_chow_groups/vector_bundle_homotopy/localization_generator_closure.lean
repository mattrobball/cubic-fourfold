module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Closure step of the localization lift generator: an integral closed substack `W` of the
open complement `U` has a closure `W̄` in `X`, integral closed of the same dimension, whose
inverse image along `j : U → X` has `W` as its only reduced component. -/
@[blueprint "localization_generator_closure"]
theorem localizationGeneratorClosure
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (hW : W.dimension = if 0 ≤ k + 0 + 1 then ((k + 0 + 1).toNat : WithBot ℕ∞) else ⊥) :
    ∃ Wbar : IntegralClosedSubstack X,
      Wbar.dimension = (if 0 ≤ k + 0 + 1 then ((k + 0 + 1).toNat : WithBot ℕ∞) else ⊥) ∧
      IsInverseImageComponent (Z₀.openComplement X).2 Wbar W ∧
      ∀ Z : IntegralClosedSubstack (Z₀.openComplement X).1,
        IsInverseImageComponent (Z₀.openComplement X).2 Wbar Z → Z = W := by
  classical
  open CategoryTheory Opposite in
  -- The open complement and its inclusion.
  let U : StackOver (Spec (CommRingCat.of K)) := (Z₀.openComplement X).1
  let j : StackOver.Hom U X := (Z₀.openComplement X).2
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points U.X) :=
    dmFiniteTypeProperStacks.pointsTopology U.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  -- The points map of `j`, the image of `|W|`, and its closure `T` in `|X|`.
  obtain ⟨φ, hφcont, hφmk⟩ := exists_continuous_points_map_mk j.left
  have hφeq : φ = stackPointsMap j.left := by
    funext q
    induction q using Quot.ind with
    | _ a =>
      rw [hφmk a, stackPointsMap_mk]
  have hφemb : @Topology.IsEmbedding _ _ (dmFiniteTypeProperStacks.pointsTopology U.X)
      (dmFiniteTypeProperStacks.pointsTopology X.X) φ := by
    rw [hφeq]
    exact (openComplementPointsMap_isOpenEmbedding X Z₀).isEmbedding
  let Sset : Set (dmFiniteTypeProperStacks.points X.X) :=
    φ '' Set.range W.W.pointsMap
  let Tset : Set (dmFiniteTypeProperStacks.points X.X) :=
    @closure _ (dmFiniteTypeProperStacks.pointsTopology X.X) Sset
  have hSirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X) Sset := by
    have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology X.X) (φ ∘ W.W.pointsMap) :=
      @Continuous.comp _ _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology U.X)
        (dmFiniteTypeProperStacks.pointsTopology X.X) _ _ hφcont
        W.W.pointsMap_embedding.continuous
    have h := @IsIrreducible.image _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology X.X) _
      (@IrreducibleSpace.isIrreducible_univ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _) (φ ∘ W.W.pointsMap) hcont.continuousOn
    show @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (φ '' Set.range W.W.pointsMap)
    rw [Set.image_univ] at h
    exact (Set.range_comp φ W.W.pointsMap).symm ▸ h
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X) Tset :=
    hSirr.closure
  obtain ⟨Wbar, hWbar⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX Tset
      (@isClosed_closure _ (dmFiniteTypeProperStacks.pointsTopology X.X) _) hTirr
  -- The morphism `|W| → X` through `U`.
  let : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  let fW : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.W.toStack X.X :=
    Pseudofunctor.StrongTrans.vcomp W.W.objects.ι j.left
  -- `W` is contained in the inverse image of `Wbar`.
  have hcontW : IsContainedInInverseImage j.left Wbar.W W.W := by
    refine (isContainedInInverseImage_iff j.left Wbar.W W.W).mpr ?_
    intro T x hx
    rw [inverseImage_prop_iff]
    have h := IntegralClosedSubstack.map_mem_of_fieldPoints W fW Wbar.W (fun a => ?_) T ⟨x, hx⟩
    · exact h
    · -- field point of `W` maps into `Wbar`
      have hmem : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (fW.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈ Tset := by
        refine subset_closure ?_
        refine ⟨W.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩), ⟨_, rfl⟩, ?_⟩
        exact hφmk ⟨a.S, a.isSpecOfField, a.x.obj⟩
      exact (hWbar ⟨a.S, a.isSpecOfField, (fW.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr hmem
  -- Any integral `Z` in `U` contained in the inverse image of `Wbar` lies in `W`:
  -- its points map into the closure of `|W|` in `|X|` and also into `|U|`, and `φ`
  -- is an embedding, so they lie in `|W|` itself.
  have huniq : ∀ Z : IntegralClosedSubstack U,
      IsContainedInInverseImage j.left Wbar.W Z.W → Z.W ≤ W.W := by
    intro Z hZcont
    let : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
    rw [ClosedSubstack.le_iff]
    intro T x hx
    have h := IntegralClosedSubstack.map_mem_of_fieldPoints Z Z.W.objects.ι W.W (fun a => ?_)
      T ⟨x, hx⟩
    · exact h
    · have hcont := isContainedInInverseImage_apply hZcont ⟨op a.S⟩ a.x.obj a.x.property
      have hmemT : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (j.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) ∈ Tset :=
        (hWbar ⟨a.S, a.isSpecOfField,
          (j.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩).mp hcont
      have hpre : (show dmFiniteTypeProperStacks.points U.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
          @closure _ (dmFiniteTypeProperStacks.pointsTopology U.X)
            (Set.range W.W.pointsMap) := by
        have h1 := hφemb.isInducing.closure_eq_preimage_closure_image
          (s := Set.range W.W.pointsMap)
        rw [h1]
        show φ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :
          dmFiniteTypeProperStacks.points U.X) ∈ Tset
        exact (hφmk ⟨a.S, a.isSpecOfField, a.x.obj⟩).symm ▸ hmemT
      rw [W.W.pointsMap_isClosed_range.closure_eq] at hpre
      obtain ⟨p, hp⟩ := hpre
      induction p using Quot.ind with
      | _ b =>
        exact ClosedSubstack.mem_of_points_eq W.W
          ⟨a.S, a.isSpecOfField, a.x.obj⟩ ⟨b.S, b.isSpecOfField, b.x.obj⟩ hp.symm
          b.x.property
  have hcompW : IsInverseImageComponent j Wbar W :=
    ⟨hcontW, fun Z hZ _ => huniq Z hZ⟩
  refine ⟨Wbar, ?_, hcompW, ?_⟩
  · obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast Wbar
    have hflat := flat_pullback_dimension_over_field K hU hX j hj 0 hjdim (d : ℤ) Wbar
      (by simp [hd]) (Int.natCast_nonneg d) W hcompW
    have hWdim : W.dimension = (d : WithBot ℕ∞) := by simpa using hflat
    exact hd.trans (hWdim.symm.trans hW)
  · intro Z hZ
    have hZW : Z.W = W.W :=
      le_antisymm (huniq Z hZ.1) (hZ.2 W hcontW (huniq Z hZ.1))
    exact integralClosedSubstack_eq_of_W_eq hZW

end HodgeAtoms.Stack
