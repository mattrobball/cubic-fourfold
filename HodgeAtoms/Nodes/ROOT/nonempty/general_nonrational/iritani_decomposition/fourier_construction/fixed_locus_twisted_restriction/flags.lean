module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_rank
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.etale_local_finite_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.boundary_virtual_compatibility.finite_representable_proper
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleColimits

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import Mathlib.Data.Fintype.Perm

public section
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Stacks.Morphisms
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- A morphism of separated finite type DM stacks split over a surjective étale atlas as a finite family of identity maps is proper and flat of relative dimension zero, with finite locally free scheme base changes of rank the cardinality of the family. -/
theorem bigJFixed_flags_of_fintype {K : Type u} [Field K]
    {B Z : StackOver (Spec (CommRingCat.of K))}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) (I : Type) [Fintype I] {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (R : SpaceRep q.left p)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅
      Over.mk R.toBase)) :
    IsProperMorphismDMStacks hB hZ q ∧ IsFlatMorphismDMStacks q.left ∧
    IsPureRelativeDimensionDMStacks q.left 0 ∧
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.X),
      ∃ (V : Scheme.{u}) (g : V ⟶ T) (qV : StackInGroupoids.Hom (schemeStack V) B.X),
        IsFiniteLocallyFreeOfRank g (Fintype.card I) ∧ IsTwoCartesian qV (schemeStackMap g) q.left t := by
  let f := Sigma.desc fun _ : I => 𝟙 U
  have hfe := Stacks.FundamentalGroup.finiteEtale_sigmaDesc (f := fun _ : I => 𝟙 U)
    (fun _ => ⟨inferInstance, inferInstance⟩)
  have hf : IsFinite f := hfe.1
  have het : Etale f := hfe.2
  have cart {T V : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z.X)
      (A : SpaceRep q.left t) (g : V ⟶ T) (e : yoneda.obj V ≅ A.space)
      (he : e.hom ≫ A.toBase = yoneda.map g) :
      ∃ l : StackInGroupoids.Hom (schemeStack V) B.X, IsTwoCartesian l (schemeStackMap g) q.left t := by
    have h := spaceRep_isTwoCartesian (X := B.X) (Y := Z.X) q.left t A e
    have hg : yoneda.preimage (e.hom ≫ A.toBase) = g := by rw [he, Functor.preimage_map]
    dsimp only at h
    rw [← hg]
    exact ⟨_, h⟩
  obtain ⟨e⟩ := hR
  obtain ⟨l, hl⟩ := cart p R f ((Over.forget _).mapIso e) (Over.w e.hom)
  have : PureRelativeDimension 0 f := PureRelativeDimension.of_locallyQuasiFinite _
  obtain ⟨flat, pure⟩ := isFlat_and_pure_of_isTwoCartesian_of_locallyLiftable hl
    (locallyLiftable_of_isRepresentableWith p hpEt hpSurj)
    (schemeStackMap_isFlatMorphismDMStacks (φ := f))
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := f) (n := 0))
  have rep (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.X) :
      ∃ (A : SpaceRep q.left t) (V : Scheme.{u}) (g : V ⟶ T) (i : yoneda.obj V ≅ A.space),
        IsFinite g ∧ i.hom ≫ A.toBase = yoneda.map g := by
    obtain ⟨A⟩ := nonempty_spaceRep_of_etale_atlas (S := B.X) (W := Z.X)
      q.left p hpEt hpSurj R T t
    exact ⟨A, FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      A.isAlgebraicSpace A.toBase (spaceRep_etaleLocal_finite_of_atlas (S := B.X) (W := Z.X)
        q.left p hpEt hpSurj f hf R ⟨e⟩ T t A)⟩
  refine ⟨isProperMorphismDMStacks_of_holdsViaSome_isFinite hB hZ q ?_, flat, pure, ?_⟩
  · refine ⟨B.X.isGroupoid, Z.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨A, V, g, i, hg, hi⟩ := rep T t
    refine ⟨A, ⟨V, i.hom, EtaleAtlas.of_isIso _⟩, ?_⟩
    change IsFinite (yoneda.preimage (i.hom ≫ A.toBase))
    rw [hi, Functor.preimage_map]
    exact hg
  · intro T t
    obtain ⟨A, V, g, i, _, hi⟩ := rep T t
    obtain ⟨r, hr⟩ := cart t A g i hi
    exact ⟨V, g, r, (bigJFixed_ordering_rank_of_fintype (S := B.X) (W := Z.X) q.left p
      hpEt hpSurj I R ⟨e⟩ t A g ⟨Over.isoMk i hi⟩).2, hr⟩

/-- The map forgetting the order of the slots, trivialized over one
atlas by the permutations, satisfies the Chow degree theorem's hypotheses. -/
theorem bigJFixed_flags {K : Type u} [Field K]
    {B Z : StackOver (Spec (CommRingCat.of K))}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) (m : ℕ) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (R : SpaceRep q.left p)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : Equiv.Perm (Fin m) => 𝟙 U)) ≅
      Over.mk R.toBase)) :
    IsProperMorphismDMStacks hB hZ q ∧ IsFlatMorphismDMStacks q.left ∧
    IsPureRelativeDimensionDMStacks q.left 0 ∧
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.X),
      ∃ (V : Scheme.{u}) (g : V ⟶ T) (qV : StackInGroupoids.Hom (schemeStack V) B.X),
        IsFiniteLocallyFreeOfRank g m.factorial ∧ IsTwoCartesian qV (schemeStackMap g) q.left t := by
  simpa only [Fintype.card_perm, Fintype.card_fin] using
    bigJFixed_flags_of_fintype hB hZ q (Equiv.Perm (Fin m)) p hpEt hpSurj R hR

end HodgeAtoms
