module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.fibre_dimension_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_lift_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_antichain
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api

import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Fibre identification in the flat base-change setup: for generic points
`ηZ`, `ηW`, `ηT`, `ηV` transported as in
`cartesianChartBranch_genericPoints`, the fibre of the point space of `Z`
over `ηW` along `g'` and the fibre of the point space of `T` over `ηV`
along `g` have the same Krull dimension: both are the generic fibre of
`g` over `ηV` (the first base-changed along the residue-field extension
from `ηV` to `ηW` in the Cartesian square `X' = X ×_Y Y'`), and Krull
dimension is unchanged by field extension. -/
@[blueprint "cartesian_generic_fibre_dimension_eq"]
theorem cartesianGenericFibre_dimension_eq {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1)
    (ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (ηW : dmFiniteTypeProperStacks.points W.1.W.toStack)
    (ηT : dmFiniteTypeProperStacks.points T.1.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
    (hηZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      ηZ Set.univ)
    (hηW : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
      ηW Set.univ)
    (hηT : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
      ηT Set.univ)
    (hηV : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
      ηV Set.univ)
    (eZW : stackPointsMap g'.left (Z.1.W.pointsMap ηZ) = W.1.W.pointsMap ηW)
    (eZT : stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap ηZ) =
      T.1.W.pointsMap ηT)
    (eWV : stackPointsMap p.left (W.1.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (eTV : stackPointsMap g.left (T.1.W.pointsMap ηT) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack
    topologicalKrullDim
      {η : dmFiniteTypeProperStacks.points Z.1.W.toStack //
        stackPointsMap g'.left (Z.1.W.pointsMap η) = W.1.W.pointsMap ηW} =
    topologicalKrullDim
      {η : dmFiniteTypeProperStacks.points T.1.W.toStack //
        stackPointsMap g.left (T.1.W.pointsMap η) =
          (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV} := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y'.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y'.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct p g).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct p g).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y'.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hcont_map : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap φ) := by
    intro A B φ
    obtain ⟨f, hfcont, hf⟩ := stackPoints_map_continuous φ
    have hfeq : f = stackPointsMap φ := by
      funext q
      obtain ⟨a, rfl⟩ := Quot.exists_rep (show StackPoints A from q)
      obtain ⟨S, hS, x⟩ := a
      rw [hf ⟨S, hS, x⟩, stackPointsMap_mk]
    rwa [hfeq] at hfcont
  -- The map from the point space of `Z` to that of `W` induced by `g'`.
  have hexZ : ∀ z : dmFiniteTypeProperStacks.points Z.1.W.toStack,
      ∃ w : dmFiniteTypeProperStacks.points W.1.W.toStack,
        W.1.W.pointsMap w = stackPointsMap g'.left (Z.1.W.pointsMap z) := by
    intro z
    obtain ⟨a, rfl⟩ := Quot.exists_rep (show StackPoints Z.1.W.toStack from z)
    refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
      ⟨(g'.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj,
        isContainedInInverseImage_apply Z.2.1 ⟨op a.S⟩ a.x.obj a.x.property⟩⟩, ?_⟩
    exact (show W.1.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField,
        ⟨(g'.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj,
          isContainedInInverseImage_apply Z.2.1 ⟨op a.S⟩ a.x.obj a.x.property⟩⟩) =
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (g'.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ from rfl).trans
      ((stackPointsMap_mk g'.left a.S a.isSpecOfField a.x.obj).symm.trans
        (congrArg (stackPointsMap g'.left)
          (show Z.1.W.pointsMap (Quot.mk _ a) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ from rfl).symm))
  choose ψZ hψZ using hexZ
  have hψZcont : Continuous ψZ := by
    have h1 : Continuous (W.1.W.pointsMap ∘ ψZ) := by
      have heq : (W.1.W.pointsMap ∘ ψZ) =
          stackPointsMap g'.left ∘ Z.1.W.pointsMap := funext fun z => hψZ z
      rw [heq]
      exact (hcont_map g'.left).comp Z.1.W.pointsMap_embedding.continuous
    exact (W.1.W.pointsMap_embedding.isInducing.continuous_iff).mpr h1
  -- The map from the point space of `T` to that of the reduced image induced by `g`.
  have hexT : ∀ t : dmFiniteTypeProperStacks.points T.1.W.toStack,
      ∃ v : dmFiniteTypeProperStacks.points
          (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack,
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap v =
          stackPointsMap g.left (T.1.W.pointsMap t) := by
    intro t
    obtain ⟨a, rfl⟩ := Quot.exists_rep (show StackPoints T.1.W.toStack from t)
    refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
      ⟨(g.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj,
        isContainedInInverseImage_apply hT.1 ⟨op a.S⟩ a.x.obj a.x.property⟩⟩, ?_⟩
    exact (show (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap
        (Quot.mk _ ⟨a.S, a.isSpecOfField,
          ⟨(g.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj,
            isContainedInInverseImage_apply hT.1 ⟨op a.S⟩ a.x.obj a.x.property⟩⟩) =
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (g.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ from rfl).trans
      ((stackPointsMap_mk g.left a.S a.isSpecOfField a.x.obj).symm.trans
        (congrArg (stackPointsMap g.left)
          (show T.1.W.pointsMap (Quot.mk _ a) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ from rfl).symm))
  choose ψT hψT using hexT
  have hψTcont : Continuous ψT := by
    have h1 : Continuous
        ((Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ∘ ψT) := by
      have heq : ((Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ∘ ψT) =
          stackPointsMap g.left ∘ T.1.W.pointsMap := funext fun t => hψT t
      rw [heq]
      exact (hcont_map g.left).comp T.1.W.pointsMap_embedding.continuous
    exact ((Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap_embedding.isInducing.continuous_iff).mpr h1
  -- The factorisation point map from the point space of `Z` to that of `T`.
  have hexφ : ∀ z : dmFiniteTypeProperStacks.points Z.1.W.toStack,
      ∃ t : dmFiniteTypeProperStacks.points T.1.W.toStack,
        T.1.W.pointsMap t =
          stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z) := by
    intro z
    obtain ⟨-, -, factorZ, -, ⟨eZ⟩, -⟩ := Classical.choose_spec
      (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)
    have ht0 : (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.pointsMap
        (stackPointsMap factorZ.left z) =
        stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z) := by
      have step1 : (Classical.choose (reducedImageFactorization hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.pointsMap
          (stackPointsMap factorZ.left z) =
          stackPointsMap ((Classical.choose (reducedImageFactorization hX' hY'
            (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.inclusionOver Y').left
            (stackPointsMap factorZ.left z) :=
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver Y'
          (Classical.choose (reducedImageFactorization hX' hY'
            (StackOver.twoFibreProductSnd p g) hp' Z.1)).W) _).symm
      have h2 := congrFun (stackPointsMap_comp_of_iso factorZ.left
        ((Classical.choose (reducedImageFactorization hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.inclusionOver Y').left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left) eZ) z
      have h3 := congrFun (stackPointsMap_comp_of_iso
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        (StackOver.twoFibreProductSnd p g).left
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left) (Iso.refl _)) z
      have h4 : stackPointsMap (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left z =
          Z.1.W.pointsMap z :=
        congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ Z.1.W) z
      exact step1.trans (h2.trans (h3.symm.trans (congrArg _ h4)))
    have hrange : Set.range (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.pointsMap =
        Set.range T.1.W.pointsMap := by rw [himg]
    have hmem : stackPointsMap (StackOver.twoFibreProductSnd p g).left
        (Z.1.W.pointsMap z) ∈ Set.range T.1.W.pointsMap := by
      rw [← hrange, ← ht0]
      exact ⟨stackPointsMap factorZ.left z, rfl⟩
    exact hmem
  choose φ hφ using hexφ
  have hφcont : Continuous φ := by
    have h1 : Continuous (T.1.W.pointsMap ∘ φ) := by
      have heq : (T.1.W.pointsMap ∘ φ) =
          stackPointsMap (StackOver.twoFibreProductSnd p g).left ∘ Z.1.W.pointsMap :=
        funext fun z => hφ z
      rw [heq]
      exact (hcont_map _).comp Z.1.W.pointsMap_embedding.continuous
    exact (T.1.W.pointsMap_embedding.isInducing.continuous_iff).mpr h1
  have hφηZ : φ ηZ = ηT :=
    T.1.W.pointsMap_injective ((hφ ηZ).trans eZT)
  -- Commutativity of the Cartesian square on point spaces.
  have hsquare : ∀ z : dmFiniteTypeProperStacks.points (StackOver.twoFibreProduct p g).X,
      stackPointsMap g.left
          (stackPointsMap (StackOver.twoFibreProductSnd p g).left z) =
        stackPointsMap p.left (stackPointsMap g'.left z) := by
    intro z
    let fstHom : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X X.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
    let sndHom : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X Y'.X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left
    have hsnd : sndHom = (StackOver.twoFibreProductSnd p g).left := rfl
    have hfst : g'.left = fstHom := hg'proj
    have hcompfst : stackPointsMap p.left ∘ stackPointsMap fstHom =
        stackPointsMap (sndHom.vcomp g.left) :=
      stackPointsMap_comp_of_iso fstHom p.left (sndHom.vcomp g.left)
        (TauCeti.Stack.twoFiberProduct.iso p.left g.left)
    have hcompsnd : stackPointsMap g.left ∘ stackPointsMap sndHom =
        stackPointsMap (sndHom.vcomp g.left) :=
      stackPointsMap_comp_of_iso sndHom g.left (sndHom.vcomp g.left) (Iso.refl _)
    exact ((congrArg (stackPointsMap g.left)
        (congrArg (fun ψ => stackPointsMap ψ z) hsnd.symm)).trans
      ((congrFun hcompsnd z).trans ((congrFun hcompfst z).symm.trans
        (congrArg (stackPointsMap p.left)
          (congrArg (fun ψ => stackPointsMap ψ z) hfst.symm)))))
  have hFZset : {z : dmFiniteTypeProperStacks.points Z.1.W.toStack |
        stackPointsMap g'.left (Z.1.W.pointsMap z) = W.1.W.pointsMap ηW} =
      ψZ ⁻¹' {ηW} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact W.1.W.pointsMap_injective ((hψZ z).trans hz)
    · intro hz
      exact (hψZ z).symm.trans (congrArg W.1.W.pointsMap hz)
  have hFTset : {t : dmFiniteTypeProperStacks.points T.1.W.toStack |
        stackPointsMap g.left (T.1.W.pointsMap t) =
          (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV} =
      ψT ⁻¹' {ηV} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro ht
      exact (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap_injective
        ((hψT t).trans ht)
    · intro ht
      exact (hψT t).symm.trans
        (congrArg (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ht)
  let f : (ψZ ⁻¹' {ηW}) → (ψT ⁻¹' {ηV}) := fun z => ⟨φ z.val, by
    apply (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap_injective
    exact (hψT _).trans ((congrArg _ (hφ _)).trans ((hsquare _).trans
      ((congrArg _ (hψZ _).symm).trans ((congrArg _ (congrArg _ z.property)).trans eWV))))⟩
  have hfcont : Continuous f := by
    apply Continuous.subtype_mk
    exact hφcont.comp continuous_subtypeVal
  have hspec : SpecializingMap f := by
    intro a b hab
    have hab' : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        (φ a.val) b.val := Topology.IsInducing.subtypeVal.specializes_iff.mpr hab
    have ha_z : stackPointsMap g'.left (Z.1.W.pointsMap a.val) =
        W.1.W.pointsMap ηW :=
      (hψZ a.val).symm.trans (congrArg _ a.property)
    have hb_t : stackPointsMap g.left (T.1.W.pointsMap b.val) =
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV :=
      (hψT b.val).symm.trans (congrArg _ b.property)
    obtain ⟨z', hz'spec, hz'φ, hz'fst⟩ := cartesianGenericFibre_lift_specialization
      hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W hV T hT Z himg ηZ ηW ηT ηV
      hηZ hηW hηT hηV eZW eZT eWV eTV φ hφ a.val ha_z b.val hb_t hab'
    refine ⟨⟨z', W.1.W.pointsMap_injective ((hψZ z').trans hz'fst)⟩, ?_, Subtype.ext hz'φ⟩
    exact Topology.IsInducing.subtypeVal.specializes_iff.mp hz'spec
  have hsurj : Function.Surjective f := by
    rintro ⟨t', ht'⟩
    have ht'_eq : ψT t' = ηV := ht'
    have ht'2 : stackPointsMap g.left (T.1.W.pointsMap t') =
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV :=
      (hψT t').symm.trans (congrArg _ ht'_eq)
    have hspec : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        (φ ηZ) t' := by
      rw [hφηZ]
      apply specializes_iff_mem_closure.mpr
      rw [hηT.def]
      exact Set.mem_univ t'
    obtain ⟨z', -, hz'φ, hz'fst⟩ := cartesianGenericFibre_lift_specialization
      hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W hV T hT Z himg ηZ ηW ηT ηV
      hηZ hηW hηT hηV eZW eZT eWV eTV φ hφ ηZ eZW t' ht'2 hspec
    exact ⟨⟨z', W.1.W.pointsMap_injective ((hψZ z').trans hz'fst)⟩, Subtype.ext hz'φ⟩
  have hanti : ∀ a b : (ψZ ⁻¹' {ηW}), b ⤳ a → f b = f a → b = a := by
    intro a b hgen_sub hfeq
    have hgen' : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
        b.val a.val := Topology.IsInducing.subtypeVal.specializes_iff.mpr hgen_sub
    have hφeq : φ b.val = φ a.val := congrArg Subtype.val hfeq
    have ha_eq : stackPointsMap g'.left (Z.1.W.pointsMap a.val) =
        W.1.W.pointsMap ηW :=
      (hψZ a.val).symm.trans (congrArg _ a.property)
    have hb_eq : stackPointsMap g'.left (Z.1.W.pointsMap b.val) =
        W.1.W.pointsMap ηW :=
      (hψZ b.val).symm.trans (congrArg _ b.property)
    have hvaleq : b.val = a.val := cartesianGenericFibre_antichain
      hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W hV T hT Z himg ηZ ηW ηT ηV
      hηZ hηW hηT hηV eZW eZT eWV eTV φ hφ a.val b.val ha_eq hb_eq hgen' hφeq
    exact Subtype.ext hvaleq
  haveI : QuasiSober (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    stackPoints_quasiSober (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
      (closedSubstack_inherits_stack_properties _ Z.1)
  haveI : QuasiSober (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
    stackPoints_quasiSober (T.1.W.toStackOver Y')
      (closedSubstack_inherits_stack_properties _ T.1)
  haveI : T0Space (dmFiniteTypeProperStacks.points W.1.W.toStack) :=
    integralClosedSubstack_points_t0Space hX W.1
  haveI : T0Space (dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack) :=
    integralClosedSubstack_points_t0Space hY _
  haveI : T0Space (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    integralClosedSubstack_points_t0Space hX' Z.1
  haveI : T0Space (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
    integralClosedSubstack_points_t0Space hY' T.1
  haveI : QuasiSober (ψZ ⁻¹' {ηW}) :=
    quasiSober_preimage_singleton_of_genericPoint hψZcont hηW
  haveI : QuasiSober (ψT ⁻¹' {ηV}) :=
    quasiSober_preimage_singleton_of_genericPoint hψTcont hηV
  have hdimψ : topologicalKrullDim (ψZ ⁻¹' {ηW}) =
      topologicalKrullDim (ψT ⁻¹' {ηV}) := by
    letI : Preorder (ψZ ⁻¹' {ηW}) := specializationPreorder _
    letI : Preorder (ψT ⁻¹' {ηV}) := specializationPreorder _
    have hstrict : StrictMono f := by
      intro a b hab
      change b ⤳ a ∧ ¬a ⤳ b at hab
      refine ⟨hab.1.map hfcont, fun hback => ?_⟩
      have heq : f b = f a := ((hab.1.map hfcont).antisymm hback).eq
      have habEq : b = a := hanti a b hab.1 heq
      exact hab.2 (habEq ▸ specializes_rfl)
    have hlift : ∀ a b, b < f a → ∃ a', a' < a ∧ f a' = b := by
      intro a b hb
      obtain ⟨a', haa', hfa'⟩ := hspec hb.le
      refine ⟨a', ⟨haa', fun hback => hb.2 ?_⟩, hfa'⟩
      change a' ⤳ a at hback
      have hback' := hback.map hfcont
      rwa [hfa'] at hback'
    have hheight := Order.height_eq_of_strictMono f hstrict hlift
    rw [TauCeti.topologicalKrullDim_eq_iSup_height, TauCeti.topologicalKrullDim_eq_iSup_height]
    simp_rw [hheight]
    apply le_antisymm
    · exact iSup_le fun a => le_iSup (fun b => (Order.height b : WithBot ℕ∞)) (f a)
    · refine iSup_le fun b => ?_
      obtain ⟨a, rfl⟩ := hsurj b
      exact le_iSup (fun a => (Order.height (f a) : WithBot ℕ∞)) a
  rw [← hFZset, ← hFTset] at hdimψ
  exact hdimψ

end HodgeAtoms.Stack
