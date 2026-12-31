module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.alg_space_points_agreement
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.normalization_proper_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point_public.stackToAlgSpacePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme atlas of the normalization source: a reduced locally finite-type scheme `U` of
dimension `k + 1` with a representable étale surjective atlas to the normalization source
stack, whose composite presheaf morphism to `M₂` has dense range on points. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.source_atlas"]
theorem normalizationGenericFibre_atlas_source {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom)) :
    ∃ (U : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced U)
      (pU : U ⟶ Spec (CommRingCat.of K)) (_ : LocallyOfFiniteType pU)
      (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
      (φ : yoneda.obj U ⟶ M₂.left.obj),
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) ∧
      φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left) ∧
      DenseRange (Points.map φ) := by
  obtain ⟨U, a, haE, haS⟩ := νM₁.sourceWhole.etaleAtlas_exists
  have hred : AlgebraicGeometry.IsReduced U :=
    νM₁.sourceWhole.etaleAtlases_reduced U a haE haS
  have hdimU : topologicalKrullDim U = νM₁.sourceWhole.dimension :=
    νM₁.sourceWhole.dimension_eq_atlas U a haE haS
  have hsrcdim : νM₁.sourceWhole.dimension = MW₁.dimension :=
    HodgeAtoms.Stack.IntegralSubstack.source_dimension_eq
      (StackOver.ofAlgSpace M₁) MW₁ νM₁
  have hMWdim : MW₁.dimension = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hMW₁_dim]
    split_ifs with h
    · have hkk : (k + 1).toNat = k.toNat + 1 := by omega
      rw [hkk]
    · omega
  have hdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdimU, hsrcdim, hMWdim]
  -- The atlas as a strong transformation into the normalization source `S`.
  set α : (schemeStack U).toSchPseudofunctor.StrongTrans
        νM₁.source.X.toSchPseudofunctor :=
    a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left with hαdef
  have hαiff (Q : BaseHomProperty.{u}) :
      IsRepresentableWith Q α ↔ IsRepresentableWith Q a := by
    let : (νM₁.sourceWhole.W.objects :
        νM₁.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      νM₁.sourceWhole.W.isClosedUnderMapObj
    exact IntegralSubstack.closedSubstackTop_repIff
      (f := a.vcomp (Pseudofunctor.ObjectProperty.ι νM₁.sourceWhole.W.objects))
      νM₁.sourceWhole.W.isClosedUnderMapObj νM₁.source_is_whole rfl Q
  have hαE : IsRepresentableWith (HoldsViaSome @Etale) α := (hαiff _).mpr haE
  have hαS : IsRepresentableWith (HoldsViaSome @Surjective) α := (hαiff _).mpr haS
  have hαSmooth : IsRepresentableWith (HoldsViaSome @Smooth) α := by
    refine ⟨hαE.1, hαE.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hαE.2.2 T t
    have hEt : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A2 : SmoothAtlas νM₁.source.X.toSchPseudofunctor :=
    { U := U
      map := α
      isSmooth := hαSmooth
      isSurjective := hαS }
  obtain ⟨hAlgS, A1, _hqc, hLFT1⟩ := νM₁.sourceWhole.isFiniteType
  have hLFT : LocallyOfFiniteType (νM₁.source.atlasStr A2) :=
    finite_type_atlas_lft_transfer νM₁.source hAlgS A1 A2 hLFT1
  -- The composite to `M₁`, as a presheaf morphism, and its dense point range.
  set β : νM₁.source.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor :=
    (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left with hβdef
  set τ1 : (schemeStack U).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor :=
    α.vcomp β with hτ1def
  set ψ : yoneda.obj U ⟶ M₁.left.obj := homOfStrongTrans τ1 with hψdef
  have hψdense : DenseRange (Points.map ψ) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points MW₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₁).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₁).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let : TopologicalSpace (dmFiniteTypeProperStacks.points
        (MW₁.W.toStackOver (StackOver.ofAlgSpace M₁)).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨e, he⟩ := coarseMap_algSpacePointsAgreement M₁
    have hcompat (x : dmFiniteTypeProperStacks.points (schemeStack U)) :
        e.symm (stackPointsMap τ1 x) =
          Points.map ψ (stackToAlgSpacePoint (AlgSpace.ofScheme.obj U) x) := by
      induction x using Quot.ind with
      | _ a =>
        obtain ⟨S, hS, m⟩ := a
        erw [stackPointsMap_mk τ1 S hS m, he ⟨S, hS, (τ1.app ⟨op S⟩).toFunctor.obj m⟩,
          stackToAlgSpacePoint_schemeStack_mk, Points.map_mk]
        have h := (Pseudofunctor.StrongTrans.isoApp
          (mapNatTransHomOfStrongTransIso τ1) ⟨op S⟩).hom.toNatTrans.app m
        exact congrArg (fun x => Points.mk ⟨S, hS, x⟩) (hom_eq M₁.left.obj h).symm
    have hαsurj : Function.Surjective (stackPointsMap α) := by
      intro y
      obtain ⟨s, hs⟩ := (points_atlas_and_space_agreement.2 A2).2.2 y
      refine ⟨StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) s, ?_⟩
      rw [stackPointsMap_ofScheme_comp]
      exact (dmFiniteTypeProperStacks_pointOfScheme α s).symm.trans hs
    have hνdense : DenseRange (stackPointsMap νM₁.nu.left) := by
      refine (coarseModuli_normalization_proper_dense MW₁ νM₁).2.mono ?_
      rintro _ ⟨⟨S, hS, x⟩, rfl⟩
      exact ⟨Quot.mk _ ⟨S, hS, x⟩, stackPointsMap_mk νM₁.nu.left S hS x⟩
    have hβdense : DenseRange (stackPointsMap β) := by
      erw [← stackPointsMap_comp_of_iso νM₁.nu.left
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left β (Iso.refl _),
        ClosedSubstack.stackPointsMap_inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W]
      exact (MW₁.W.pointsMap_surjective_of_objects_top hMW₁_top).denseRange.comp
        hνdense MW₁.W.pointsMap_embedding.continuous
    have hτ1dense : DenseRange (stackPointsMap τ1) := by
      rw [← stackPointsMap_comp_of_iso α β τ1 (Iso.refl _)]
      exact hβdense.mono (by
        rintro _ ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := hαsurj y
        exact ⟨x, rfl⟩)
    have hcompdense : DenseRange (e.symm ∘ stackPointsMap τ1) :=
      e.symm.surjective.denseRange.comp hτ1dense e.symm.continuous
    exact hcompdense.mono (by
      rintro _ ⟨z, rfl⟩
      exact ⟨stackToAlgSpacePoint (AlgSpace.ofScheme.obj U) z, (hcompat z).symm⟩)
  let φ : yoneda.obj U ⟶ M₂.left.obj := homOfStrongTrans (τ1.vcomp gStack.left)
  have hφeq : φ = ψ ≫ g.left.hom := by
    dsimp only [φ]
    rw [hg_eq]
    change homOfStrongTrans (τ1 ≫ ofPresheafHom g.left.hom) = ψ ≫ g.left.hom
    have hg_roundtrip : homOfStrongTrans (ofPresheafHom g.left.hom) = g.left.hom := by
      ext c x
      have h := (Pseudofunctor.StrongTrans.isoApp
        (mapNatTransHomOfStrongTransIso (ofPresheafHom g.left.hom)) ⟨c⟩).hom.toNatTrans.app ⟨⟨x⟩⟩
      exact hom_eq M₂.left.obj h
    calc
      homOfStrongTrans (τ1 ≫ ofPresheafHom g.left.hom) =
          ψ ≫ homOfStrongTrans (ofPresheafHom g.left.hom) :=
        homOfStrongTrans_functorial.2.1 (X := yoneda.obj U) τ1 (ofPresheafHom g.left.hom)
      _ = _ := congrArg (fun f => ψ ≫ f) hg_roundtrip
  have hφdense : DenseRange (Points.map φ) := by
    rw [hφeq, show Points.map (ψ ≫ g.left.hom) =
        Points.map g.left.hom ∘ Points.map ψ from
      funext (pointsMap_comp ψ g.left.hom)]
    exact hg_dense.comp hψdense (pointsMap_continuous _)
  exact ⟨U, hred, νM₁.source.atlasStr A2, hLFT, a, φ, haE, haS, hdim, rfl, hφdense⟩

end HodgeAtoms.Stack
