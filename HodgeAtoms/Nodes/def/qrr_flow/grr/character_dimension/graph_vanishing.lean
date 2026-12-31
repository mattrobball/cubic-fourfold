module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.graph_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.graph_scheme
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.scheme_dimension
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- Let `g : T → F` be a map from a scheme of pure dimension `k` to a smooth projective variety. The
Chern character of the pullback of a bundle kills the fundamental class of `T` in degrees above the
dimension of `F`. -/
theorem qrrFlowGRRCharacter_scheme_eq_zero (F : SmoothProjectiveComplexVariety) (T : Over B₀)
    [IsSeparated T.hom] [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] (k : ℕ)
    [PureRelativeDimension k T.hom] (g : T.left ⟶ F.over.left) (hg : g ≫ F.over.hom = T.hom)
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (E : StackFiniteLocallyFreeModule (schemeOverStack F.over).X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (G : StackFiniteLocallyFreeModule (schemeOverStack T).X) (hG : ∀ x t, (G.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale G ≅ stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (schemeStackMap g) E))) (l : ℕ)
    (hl : TopologicalSpace.dim F.over.left < l) :
    qrrFlowGRRCharacterTotal hT G r hG l
      (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (schemeOverStack T).X m) (k : ℤ)
        (closedSubstackFundamentalChowClass (schemeOverStack T) hT (ClosedSubstack.top _) (k : ℤ))) = 0 := by
  let d := TopologicalSpace.dim F.over.left
  haveI hd : SmoothOfRelativeDimension d F.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom)
  haveI : Smooth F.over.hom := inferInstance
  haveI : IsSeparated F.over.hom := inferInstance
  haveI : QuasiCompact F.over.hom := inferInstance
  haveI : PureRelativeDimension d F.over.hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension F.over.hom).1 hd).2
  haveI : Subsingleton B₀ := inferInstance
  haveI : Flat T.hom := inferInstance
  let R : Over B₀ := Over.mk (pullback.fst T.hom F.over.hom ≫ T.hom)
  haveI : IsSeparated R.hom := by
    show IsSeparated (pullback.fst T.hom F.over.hom ≫ T.hom); infer_instance
  haveI : LocallyOfFiniteType R.hom := by
    show LocallyOfFiniteType (pullback.fst T.hom F.over.hom ≫ T.hom); infer_instance
  haveI : QuasiCompact R.hom := by
    show QuasiCompact (pullback.fst T.hom F.over.hom ≫ T.hom); infer_instance
  have hR : IsSeparatedDMFiniteType (schemeOverStack R) := schemeStackOver_dm_ft R
  have hF : IsSeparatedDMFiniteType (schemeOverStack F.over) := schemeStackOver_dm_ft F.over
  have hRpure : PureRelativeDimension (k + d) R.hom :=
    pureRelativeDimension_comp_of_flat (pullback.fst T.hom F.over.hom) T.hom d k inferInstance
      inferInstance inferInstance inferInstance inferInstance
  let Γ : T.left ⟶ pullback T.hom F.over.hom :=
    pullback.lift (𝟙 T.left) g (by rw [Category.id_comp, hg])
  have hΓfst : Γ ≫ pullback.fst T.hom F.over.hom = 𝟙 T.left := pullback.lift_fst _ _ _
  have hΓsnd : Γ ≫ pullback.snd T.hom F.over.hom = g := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion Γ :=
    isClosedImmersion_of_isSeparated_section (pullback.fst T.hom F.over.hom) Γ hΓfst
  have hker : Γ.ker.IsLocallyRegular d :=
    graphKer_isLocallyRegular T.hom F.over.hom g hg d
      (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension d F.over.hom)
  let γ : StackOver.Hom (schemeOverStack T) (schemeOverStack R) := ⟨schemeStackMap Γ, 𝟙 _, by
    show (schemeStackMap Γ).vcomp (schemeStackMap (pullback.fst T.hom F.over.hom ≫ T.hom)) =
      schemeStackMap T.hom ≫ 𝟙 (schemeStack B₀)
    rw [← schemeStackMap_comp_eq, Category.comp_id, ← Category.assoc, hΓfst, Category.id_comp]⟩
  let q : StackOver.Hom (schemeOverStack R) (schemeOverStack F.over) :=
    ⟨schemeStackMap (pullback.snd T.hom F.over.hom), 𝟙 _, by
    show (schemeStackMap (pullback.snd T.hom F.over.hom)).vcomp (schemeStackMap F.over.hom) =
      schemeStackMap (pullback.fst T.hom F.over.hom ≫ T.hom) ≫ 𝟙 (schemeStack B₀)
    rw [← schemeStackMap_comp_eq, Category.comp_id, pullback.condition]⟩
  have hγ : IsStackRegularClosedImmersionOfCodimension d γ.left := by
    show IsStackRegularClosedImmersionOfCodimension d (schemeStackMap Γ)
    obtain ⟨A, hU, hmap, -⟩ := schemeStackSmoothAtlas_spec (pullback T.hom F.over.hom)
    obtain ⟨U₀, map₀, hsm, hsurj⟩ := A
    simp only [] at hU
    subst hU
    have hmapeq : map₀ = Pseudofunctor.StrongTrans.id _ := eq_of_heq hmap
    refine @isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square _ _ _ _
      ⟨_, map₀, hsm, hsurj⟩ T.left Γ _ (𝟙 (schemeStack T.left)) ?_ hker
      (fun a' => isLocallyNoetherian_smoothAtlas_of_isSeparatedDMFiniteType hR a')
    show IsTwoCartesian (𝟙 (schemeStack T.left)) (schemeStackMap Γ) (schemeStackMap Γ) map₀
    rw [hmapeq]
    exact isTwoCartesian_identity_schemeStack Γ
  have hqflat : IsFlatMorphismDMStacks q.left :=
    schemeStackMap_isFlatMorphismDMStacks (φ := pullback.snd T.hom F.over.hom)
  have hqpure : IsPureRelativeDimensionDMStacks q.left k :=
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := pullback.snd T.hom F.over.hom)
  have hc : γ.left.vcomp q.left = schemeStackMap g := by
    show (schemeStackMap Γ).vcomp (schemeStackMap (pullback.snd T.hom F.over.hom)) = schemeStackMap g
    rw [← schemeStackMap_comp_eq, hΓsnd]
  refine qrrFlowGRRCharacter_graph_eq_zero hT hR hF γ d hγ q hqflat k hqpure (fun x => ?_) E r hr G hG
    ?_ l hl
  · have h := schemeOverStack_hasDimensionAt_of_pure R inferInstance (k + d) hRpure x
    rwa [Nat.add_comm, Nat.cast_add] at h
  · rw [hc]
    exact e

end HodgeAtoms
