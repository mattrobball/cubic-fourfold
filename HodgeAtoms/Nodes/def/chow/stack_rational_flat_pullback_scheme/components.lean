module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_toStack_eq
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_contained
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Chow
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a flat morphism of schemes `f : U ⟶ V` over a field, of pure relative dimension `r`,
whose stacks are separated finite-type Deligne–Mumford stacks: let `W` be an integral closed
substack of `h_V` of dimension `k` whose generic point is the point of `y : V`. If the cycle
`[f⁻¹(closure {y})]_{k+r}` of the scheme-theoretic inverse image is nonzero at `x : U`, then
the point of `x` is the generic point of an integral closed substack of `h_U` that is a
reduced component of the stack inverse image of `W`. -/
@[blueprint "stack_rational_flat_pullback_scheme_components"]
theorem rationalChowFlatPullback_scheme_components (K : Type u) [Field K] {U V : Scheme.{u}}
    [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (f : U ⟶ V) [f.IsOver (Spec (.of K))] [Flat f] (r : ℕ) [PureRelativeDimension r f]
    (k : ℤ) :
    let B := Spec (.of K)
    let X : StackOver B := ⟨schemeStack U,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (U ↘ B))⟩
    let Y : StackOver B := ⟨schemeStack V,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (V ↘ B))⟩
    ∀ (_hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (_hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (g : StackOver.Hom X Y),
      g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map f) →
      ∀ (_hg : IsFlatMorphismDMStacks g.left) (_hr : IsPureRelativeDimensionDMStacks g.left r)
        (W : IntegralClosedSubstack Y), W.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      ∀ y : V, (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t →
          IsRepresentableWith (HoldsViaSome @Surjective) t →
          closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) y)} =
            Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) →
      ∀ x : U, (closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι V y))
          (k + r) : AlgebraicCycle U ℤ) x ≠ 0 →
        ∃ Z : IntegralClosedSubstack X, IsInverseImageComponent g W Z ∧
          ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack),
            IsRepresentableWith (HoldsViaSome @Etale) t →
            IsRepresentableWith (HoldsViaSome @Surjective) t →
            closure {(StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)} =
              Set.range (StackPoints.ofScheme
                (t.vcomp (ClosedSubstack.inclusionOver X Z.W).left)) := by
  dsimp only
  intro hX hY g hg hflat hrel W hdim hk y hy x hx
  let B := Spec (.of K)
  let X : StackOver B := ⟨schemeStack U, ofPresheafHom (yoneda.map (U ↘ B))⟩
  let Y : StackOver B := ⟨schemeStack V, ofPresheafHom (yoneda.map (V ↘ B))⟩
  let ξ : StackPoints X.X := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x
  let η : StackPoints Y.X := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) y
  letI : TopologicalSpace (StackPoints X.X) := dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (StackPoints Y.X) := dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hxmem : f x ∈ closure ({y} : Set V) := by
    exact support_closedSubschemeCycle_pullback_subset f y (k + r) hx
  have hclosed : IsClosed (closure ({ξ} : Set (StackPoints X.X))) := isClosed_closure
  have hirr : IsIrreducible (closure ({ξ} : Set (StackPoints X.X))) :=
    isIrreducible_singleton.closure
  obtain ⟨Z, hZpoints⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX _ hclosed hirr
  obtain ⟨p, hp, hpx⟩ := closedSubschemeCycle_exists_genericPoint_of_ne_zero
    (pullback.fst f (AlgebraicGeometry.cycleComponentι V y)) (k + r) x hx
  have hpmap : pullback.snd f (AlgebraicGeometry.cycleComponentι V y) p =
      genericPoint (AlgebraicGeometry.cycleComponent V y) := by
    obtain ⟨p', hp', he⟩ :=
      (Flat.generalizingMap (pullback.snd f (AlgebraicGeometry.cycleComponentι V y)))
        ((genericPoint_spec (AlgebraicGeometry.cycleComponent V y)).specializes
          (Set.mem_univ (pullback.snd f (AlgebraicGeometry.cycleComponentι V y) p)))
    rw [← TauCeti.mem_genericPoints_iff.mp hp p' hp', he]
  have hfx : f x = y := by
    rw [← hpx, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      hpmap, HodgeAtoms.Chow.cycleComponentι_genericPoint]
  obtain ⟨T₀, t₀, ht₀, hs₀⟩ := W.etaleAtlas_exists
  have hWrange : Set.range W.W.pointsMap = closure ({η} : Set (StackPoints Y.X)) :=
    range_pointsMap_eq_closure_public Y W.W η T₀ t₀ ht₀ hs₀ (hy T₀ t₀ ht₀ hs₀)
  have hZrange : Set.range Z.W.pointsMap = closure ({ξ} : Set (StackPoints X.X)) := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quot.ind with
      | _ a =>
        rw [ClosedSubstack.pointsMap_mk]
        exact (hZpoints ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
    · induction q using Quot.ind with
      | _ a =>
        intro ha
        have hmem := (hZpoints a).mpr ha
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, ?_⟩
        exact ClosedSubstack.pointsMap_mk Z.W a.S a.isSpecOfField ⟨a.x, hmem⟩
  obtain ⟨φ, hφcont, hφmk⟩ := stackPoints_map_continuous g.left
  have hφeq : φ = stackPointsMap g.left := by
    funext q
    induction q using Quot.ind with
    | _ a =>
      exact (hφmk a).trans (stackPointsMap_mk g.left a.S a.isSpecOfField a.x).symm
  have hφξ : φ ξ = η := by
    rw [hφeq, hg]
    change stackPointsMap (show StackInGroupoids.Hom (schemeStack U) (schemeStack V) from
      ofPresheafHom (yoneda.map f))
      (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) = _
    rw [stackPointsMap_ofPresheaf_ofScheme_id_public, hfx]
  have hcomponent : IsInverseImageComponent g W Z := by
    constructor
    · apply isContainedInInverseImage_of_generic_range_pointsMap g W Z ξ φ hφcont hφmk
      · change @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X) ξ
          (Set.range Z.W.pointsMap)
        rw [hZrange]
        exact isGenericPoint_closure
      · change @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X) (φ ξ)
          (Set.range W.W.pointsMap)
        rw [hφξ, hWrange]
        exact isGenericPoint_closure
    · intro Z' hZ' hle
      obtain ⟨e, he, _⟩ := closedInclusion_schemeHomeo U
      let D : Set U := e ⁻¹' Set.range Z'.W.pointsMap
      have hDclosed : IsClosed D :=
        (ClosedSubstack.pointsMap_isClosed_range Z'.W).preimage e.continuous
      have hDirr : IsIrreducible D := by
        have hrange : IsIrreducible (Set.range Z'.W.pointsMap) := by
          letI : TopologicalSpace (StackPoints Z'.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology Z'.W.toStack
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z'.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology Z'.W.toStack
          letI : IrreducibleSpace (StackPoints Z'.W.toStack) := Z'.irreducible
          rw [← Set.image_univ]
          exact (IrreducibleSpace.isIrreducible_univ (StackPoints Z'.W.toStack)).image
            Z'.W.pointsMap (ClosedSubstack.pointsMap_embedding Z'.W).continuous.continuousOn
        change IsIrreducible (e ⁻¹' Set.range Z'.W.pointsMap)
        have heq : e.symm '' Set.range Z'.W.pointsMap = e ⁻¹' Set.range Z'.W.pointsMap := by
          simpa only [Homeomorph.symm_symm] using e.symm.image_eq_preimage_symm (Set.range Z'.W.pointsMap)
        rw [← heq]
        exact hrange.image e.symm e.symm.continuous.continuousOn
      have hxD : x ∈ D := by
        have hξZ : ξ ∈ Set.range Z.W.pointsMap := by
          rw [hZrange]
          exact subset_closure (Set.mem_singleton ξ)
        obtain ⟨q, hq⟩ := hξZ
        induction q using Quot.ind with
        | _ b =>
          rw [ClosedSubstack.pointsMap_mk] at hq
          have hb := (ClosedSubstack.le_iff.mp hle) _ b.x.obj b.x.property
          have htarget : (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ : StackPoints X.X) ∈
              Set.range Z'.W.pointsMap := by
            exact ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, ⟨b.x.obj, hb⟩⟩,
              ClosedSubstack.pointsMap_mk Z'.W b.S b.isSpecOfField ⟨b.x.obj, hb⟩⟩
          change e x ∈ Set.range Z'.W.pointsMap
          rw [he x]
          change ξ ∈ Set.range Z'.W.pointsMap
          rw [← hq]
          exact htarget
      have hDsub : D ⊆ Set.range (pullback.fst f (AlgebraicGeometry.cycleComponentι V y)) := by
        intro v hv
        obtain ⟨q, hq⟩ := hv
        induction q using Quot.ind with
        | _ b =>
          have hb := ((isContainedInInverseImage_iff g.left W.W Z'.W).mp hZ')
            _ b.x.obj b.x.property
          have hw := (inverseImage_prop_iff g.left W.W.objects _ b.x.obj).mp hb
          have hmap : φ (e v) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
              (g.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩ : StackPoints Y.X) := by
            rw [← hq, ClosedSubstack.pointsMap_mk, hφeq]
            exact stackPointsMap_mk g.left b.S b.isSpecOfField b.x.obj
          have htarget : φ (e v) ∈ Set.range W.W.pointsMap := by
            rw [hmap]
            exact ⟨Quot.mk _ ⟨b.S, b.isSpecOfField,
              ⟨(g.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj, hw⟩⟩,
              ClosedSubstack.pointsMap_mk W.W b.S b.isSpecOfField
                ⟨(g.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj, hw⟩⟩
          obtain ⟨ev, hev, _⟩ := closedInclusion_schemeHomeo V
          have hmapv : φ (e v) = ev (f v) := by
            rw [he v, hφeq, hg]
            change stackPointsMap (show StackInGroupoids.Hom (schemeStack U) (schemeStack V) from
              ofPresheafHom (yoneda.map f))
              (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) v) = _
            rw [stackPointsMap_ofPresheaf_ofScheme_id_public, hev]
          have hevim : ev '' closure ({y} : Set V) = closure ({η} : Set (StackPoints Y.X)) := by
            rw [ev.image_closure, Set.image_singleton, hev y]
            rfl
          have hfy : f v ∈ closure ({y} : Set V) := by
            rw [hWrange, hmapv, ← hevim] at htarget
            obtain ⟨w, hw, heq⟩ := htarget
            have : w = f v := ev.injective heq
            simpa only [this] using hw
          have hfy' : f v ∈ Set.range (AlgebraicGeometry.cycleComponentι V y) := by
            rw [AlgebraicGeometry.range_cycleComponentι]
            exact hfy
          obtain ⟨w, hw⟩ := hfy'
          obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback v w hw.symm
          exact ⟨z, hz⟩
      let a : U := hDirr.genericPoint
      have hgen : closure ({a} : Set U) = D := hDirr.closure_genericPoint hDclosed
      have haD : a ∈ D := hgen ▸ subset_closure (Set.mem_singleton a)
      have hax : a ⤳ x := specializes_iff_mem_closure.mpr (hgen.symm ▸ hxD)
      obtain ⟨p', hp'⟩ := hDsub haD
      have hsp : p' ⤳ p := by
        apply (pullback.fst f (AlgebraicGeometry.cycleComponentι V y)).isClosedEmbedding.isInducing.specializes_iff.mp
        rw [hp', hpx]
        exact hax
      have haeq : a = x := by
        rw [← hp', ← hpx, TauCeti.mem_genericPoints_iff.mp hp p' hsp]
      have hDeq : D = closure ({x} : Set U) := by
        rw [← haeq, hgen]
      have heD : e '' D = Set.range Z'.W.pointsMap := e.image_preimage _
      have heclosure : e '' closure ({x} : Set U) = closure ({ξ} : Set (StackPoints X.X)) := by
        rw [e.image_closure, Set.image_singleton, he x]
        rfl
      have hrange : Set.range Z'.W.pointsMap = Set.range Z.W.pointsMap := by
        rw [← heD, hDeq, heclosure, ← hZrange]
      exact le_of_eq (integralClosedCarrier_eq_of_pointRange Z' Z hrange)
  have hatlas : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X Z.W).left)) := by
    intro T t ht hs
    have hsm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
      obtain ⟨h₁, h₂, hrep⟩ := (isRepresentableWith_iff t).mp ht
      apply (isRepresentableWith_iff t).mpr
      refine ⟨h₁, h₂, ?_⟩
      intro S a
      obtain ⟨R, hR⟩ := hrep S a
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨π, ?_⟩⟩
      letI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance
    let A : SmoothAtlas Z.W.toStack.toSchPseudofunctor := ⟨T, t, hsm, hs⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t) := by
      intro q
      obtain ⟨s, hs⟩ := smoothAtlas_pointOfScheme_surjective Z.W.toStack A q
      exact ⟨s, (dmFiniteTypeProperStacks_pointOfScheme t s).symm.trans hs⟩
    rw [← hZrange]
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨s, rfl⟩ := hsurj p
      exact ⟨s, (ClosedSubstack.pointsMap_ofScheme X Z.W T t s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨StackPoints.ofScheme t s, ClosedSubstack.pointsMap_ofScheme X Z.W T t s⟩
  exact ⟨Z, hcomponent, hatlas⟩

end HodgeAtoms.Stack
