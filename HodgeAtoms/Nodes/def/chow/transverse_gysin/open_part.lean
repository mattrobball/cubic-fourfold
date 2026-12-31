module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_surjective_of_points
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Isomorphic objects over the spectrum of a field give the same point of a stack. -/
theorem stackPoints_mk_eq_of_iso {X : StackInGroupoids.{u}} {S : Scheme.{u}} (hS : IsSpecOfField S)
    {x y : X.toSchPseudofunctor.obj ⟨op S⟩} (e : Nonempty (x ≅ y)) :
    (Quot.mk _ ⟨S, hS, x⟩ : StackPoints X) = Quot.mk _ ⟨S, hS, y⟩ :=
  Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, e.map fun e => (X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso e⟩

/-- A map from a scheme sends the point of the scheme to the corresponding point of the stack. -/
theorem stackPointsMap_ofScheme_id {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X) (w : U) :
    stackPointsMap t (StackPoints.ofScheme (𝟙 (schemeStack U).toSchPseudofunctor) w) =
      StackPoints.ofScheme t w :=
  (stackPointsMap_ofScheme_comp (𝟙 (schemeStack U).toSchPseudofunctor) t w).trans
    (ofScheme_eq_of_iso (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) t) w)

/-- **The part of a centre that is covered.** Let `i : N → S` be a closed immersion and `m : M → N` an étale
map. There is a closed substack `R` of `S` which the image of `M` avoids, such that every object of `N` whose
image in `S` avoids `R` comes, locally for the fppf topology, from `M`. -/
theorem exists_closed_complement_of_etale {B : Scheme.{u}} {S N : StackOver B} {M : StackInGroupoids.{u}}
    (hS : IsSeparatedDMFiniteType S) (hN : IsSeparatedDMFiniteType N) (i : StackOver.Hom N S)
    (hi : IsClosedImmersion i.left) (m : StackInGroupoids.Hom M N.X)
    (hm : IsRepresentableWith (HoldsViaSome @Etale) m) :
    ∃ R : ClosedSubstack S.X,
      (∀ z, stackPointsMap i.left (stackPointsMap m z) ∉
        Set.range (stackPointsMap (R.inclusionOver S).left)) ∧
      ∀ (T : Scheme.{u}) (ν : N.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ s : (R.openComplement S).1.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((R.openComplement S).2.left.app ⟨op T⟩).toFunctor.obj s ≅
            (i.left.app ⟨op T⟩).toFunctor.obj ν)) →
        ∃ σ ∈ Scheme.fppfTopology T, ∀ (W : Scheme.{u}) (f : W ⟶ T), σ f →
          ∃ y : M.toSchPseudofunctor.obj ⟨op W⟩, Nonempty ((m.app ⟨op W⟩).toFunctor.obj y ≅
            (N.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ν) := by
  have hsm : ∀ {F G : SchPseudofunctor.{u}} {f : F ⟶ G}, IsRepresentableWith (HoldsViaSome @Etale) f →
      IsRepresentableWith (HoldsViaSome @Smooth) f := fun h => ⟨h.1, h.2.1, fun T s => by
    obtain ⟨R, π, hπ⟩ := h.2.2 T s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩⟩
  have hM : IsDeligneMumford M := isDeligneMumford_of_representable m
    ⟨hm.1, hm.2.1, fun T t => (hm.2.2 T t).imp fun _ _ => trivial⟩ hN.1
  obtain ⟨U, a, haE, haS⟩ := hM.exists_etale_atlas
  have haM : IsRepresentableWith (HoldsViaSome @Smooth) a := hsm haE
  let t : StackInGroupoids.Hom (schemeStack U) N.X := a.vcomp m
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t := compositionRepresentableEtale a m haE hm
  let C' : Set (StackPoints N.X) := (Set.range (StackPoints.ofScheme t))ᶜ
  have hC' : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology N.X) C' :=
    @IsOpen.isClosed_compl _ (StackPoints.instTopologicalSpace N.X) _ (isOpen_range_ofScheme t ht)
  have hinj : Function.Injective (stackPointsMap i.left) :=
    (@Topology.IsEmbedding.injective _ _ (dmFiniteTypeProperStacks.pointsTopology N.X)
      (dmFiniteTypeProperStacks.pointsTopology S.X) _ (stackPointsMap_isEmbedding_of_isClosedImmersion i.left hi))
  have hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology S.X) (stackPointsMap i.left '' C') :=
    isClosedMap_stackPointsMap_of_isProper hN hS i (isProperMorphismDMStacks_of_isClosedImmersion hN hS i hi)
      C' hC'
  obtain ⟨R, hR⟩ := exists_closedSubstack_with_point_range hS _ hC
  obtain ⟨R', hR'⟩ := exists_closedSubstack_with_point_range hN C' hC'
  refine ⟨R, fun z hz => ?_, fun T ν hν => ?_⟩
  · rw [hR] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨w, hw⟩ := smoothAtlas_pointOfScheme_surjective M ⟨U, a, haM, haS⟩ z
    refine hx ⟨w, ?_⟩
    rw [hinj hxz, ← hw]
    exact (stackPointsMap_ofScheme_comp a m w).symm.trans
      (congrArg (stackPointsMap m) (dmFiniteTypeProperStacks_pointOfScheme _ _).symm)
  · obtain ⟨s, ⟨e⟩⟩ := hν
    have hmem : (R'.openComplementObjects N.X).prop ⟨op T⟩ ν := by
      intro K _ f hf
      have hK : IsSpecOfField (Spec (.of K)) := ⟨CommRingCat.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let νf := (N.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ν
      let sf := ((R.openComplement S).1.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s
      have h₁ : (Quot.mk _ ⟨_, hK, νf⟩ : StackPoints N.X) ∈ C' := by
        rw [← hR']
        exact ⟨Quot.mk _ ⟨_, hK, ⟨νf, hf⟩⟩, by erw [stackPointsMap_mk]; rfl⟩
      have h₂ : stackPointsMap i.left (Quot.mk _ ⟨_, hK, νf⟩) ∈
          Set.range (stackPointsMap (R.inclusionOver S).left) := by
        rw [hR]
        exact ⟨_, h₁, rfl⟩
      have h₃ : stackPointsMap (R.openComplement S).2.left (Quot.mk _ ⟨_, hK, sf⟩) =
          stackPointsMap i.left (Quot.mk _ ⟨_, hK, νf⟩) := by
        erw [stackPointsMap_mk, stackPointsMap_mk]
        exact stackPoints_mk_eq_of_iso hK
          ⟨(Cat.Hom.toNatIso ((R.openComplement S).2.left.naturality f.op.toLoc)).app s ≪≫
            (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (i.left.naturality f.op.toLoc)).app ν).symm⟩
      have h₄ : stackPointsMap (R.openComplement S).2.left (Quot.mk _ ⟨_, hK, sf⟩) ∈
          (Set.range (stackPointsMap (R.inclusionOver S).left))ᶜ := by
        rw [← range_openComplement_eq]
        exact ⟨_, rfl⟩
      exact h₄ (h₃ ▸ h₂)
    let G : StackOver B := ⟨schemeStack U, t.vcomp N.toBase⟩
    let p : StackOver.Hom G N := Over.homMk t rfl
    have hpt : ∀ x, stackPointsMap p.left x ∉ Set.range (stackPointsMap (R'.inclusionOver N).left) := by
      intro x hx
      rw [hR'] at hx
      obtain ⟨w, rfl⟩ := stackPoints_ofScheme_surjective_of_isFiberwiseEquiv
        (𝟙 (schemeStack U).toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id _) x
      exact hx ⟨w, (stackPointsMap_ofScheme_id t w).symm⟩
    obtain ⟨q, hq⟩ := liftOpenComplement_of_points R' p hpt
    have hinc := isRepresentableWith_etale_of_representableOpenImmersion
      (chowLocalizationOpenComplementRepresentable N R')
    have hqE : IsRepresentableWith (HoldsViaSome @Etale) q.left :=
      isRepresentableEtale_of_comp q.left (R'.openComplement N).2.left hinc (by
        exact (congrArg (fun k : StackInGroupoids.Hom (schemeStack U) N.X =>
          IsRepresentableWith (HoldsViaSome @Etale) k) hq).mpr ht)
    have hqS : IsRepresentableWith (HoldsViaSome @Surjective) q.left := by
      refine isRepresentableWithSurjective_of_etale_stackPointsMap_surjective q.left hqE fun y => ?_
      have hy : stackPointsMap (R'.openComplement N).2.left y ∈
          (Set.range (stackPointsMap (R'.inclusionOver N).left))ᶜ := by
        rw [← range_openComplement_eq]
        exact ⟨_, rfl⟩
      rw [hR', compl_compl] at hy
      obtain ⟨w, hw⟩ := hy
      refine ⟨StackPoints.ofScheme (𝟙 (schemeStack U).toSchPseudofunctor) w, ?_⟩
      have hemb := openComplementPointsMap_isOpenEmbedding N R'
      have key : ∀ {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y},
          Topology.IsOpenEmbedding f → Function.Injective f := fun h => h.isEmbedding.injective
      refine @key _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) _ hemb _ _ ?_
      refine Eq.trans ?_ hw
      refine (congrArg _ (stackPointsMap_ofScheme_id q.left w)).trans ?_
      refine (stackPointsMap_ofScheme_comp q.left (R'.openComplement N).2.left w).trans ?_
      exact congrArg (fun f => StackPoints.ofScheme f w) hq
    have hess := isLocallyEssSurj_of_representable_smooth_surjective q.left
      (hsm hqE) hqS
    obtain ⟨σ, hσ, hl⟩ := hess.exists_covering_lift (U := T) ⟨ν, hmem⟩
    refine ⟨σ, hσ, fun W f hf => ?_⟩
    obtain ⟨x, ⟨e'⟩⟩ := hl f hf
    have h₁ : ((R'.openComplement N).2.left.app ⟨op W⟩).toFunctor.obj
        ((q.left.app ⟨op W⟩).toFunctor.obj x) = (t.app ⟨op W⟩).toFunctor.obj x :=
      congrArg (fun k : StackInGroupoids.Hom (schemeStack U) N.X => (k.app ⟨op W⟩).toFunctor.obj x) hq
    exact ⟨(a.app ⟨op W⟩).toFunctor.obj x, ⟨eqToIso h₁.symm ≪≫
      ((R'.openComplement N).2.left.app ⟨op W⟩).toFunctor.mapIso e' ≪≫
      (Cat.Hom.toNatIso ((R'.openComplement N).2.left.naturality f.op.toLoc)).app
        (show (R'.openComplement N).1.X.toSchPseudofunctor.obj ⟨op T⟩ from ⟨ν, hmem⟩)⟩⟩

end HodgeAtoms.Stack
