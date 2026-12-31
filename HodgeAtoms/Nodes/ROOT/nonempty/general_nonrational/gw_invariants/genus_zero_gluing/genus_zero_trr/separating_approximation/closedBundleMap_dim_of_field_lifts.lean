module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.relativeDimensionLE_closed_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.exists_outside_of_field_lifts
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A closed part of a positive rank bundle missing a point over each field object has relative dimension strictly smaller than the rank. -/
theorem closedBundleMap_dim_of_field_lifts {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    {w : ℕ} (hw : 0 < w) {F : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w F)
    (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X)
    (hl : ∀ x : B.X.toSchPseudofunctor.CoGrothendieck, IsSpecOfField x.base →
      ∃ y : V.total.toSchPseudofunctor.CoGrothendieck,
        (Z.openComplementObjects V.total).prop ⟨op y.base⟩ y.fiber ∧
        Nonempty ((Pseudofunctor.CoGrothendieck.map V.proj).obj y ≅ x)) :
    IsFibreDimensionLE (closedBundleMap hB V Z) (w - 1) := by
  rw [isFibreDimensionLE_iff]
  intro T t
  let x : B.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let U := (totalSpaceScheme T).obj (F.pullback x)
  let Y := bundleTotalSpace (W := B) hB.1 V
  obtain ⟨R, he, hr⟩ := bundle_spaceRep V.toBundleTotalGeography T t
  obtain ⟨a, ha⟩ : ∃ a : StackInGroupoids.Hom (schemeStack U.left) Y.X,
      IsTwoCartesian a (schemeStackMap U.hom) V.proj t := by
    have h := spaceRep_isTwoCartesian V.proj t R (eqToIso he.symm)
    dsimp only [eqToIso.hom] at h
    rw [hr, yoneda.preimage_map] at h
    exact ⟨_, h⟩
  let i := (Z.inclusionOver Y).left
  have hi : IsClosedImmersion i := Z.isClosedImmersion
  obtain ⟨A, hA⟩ := hi.2.2 U.left a
  obtain ⟨W, j, e, hj, heq⟩ := exists_scheme_of_presheaf_closedImmersion hA
  obtain ⟨b, hb⟩ : ∃ b : StackInGroupoids.Hom (schemeStack W) (Z.toStackOver Y).X,
      IsTwoCartesian b (schemeStackMap j) i a := by
    have h := spaceRep_isTwoCartesian i a A e
    dsimp only at h
    rw [heq, yoneda.preimage_map] at h
    exact ⟨_, h⟩
  have hs : SmoothOfRelativeDimension w U.hom :=
    totalSpaceScheme_smoothOfRelativeDimension (F.pullback x) (V.rank_eq x)
  have : Smooth U.hom := SmoothOfRelativeDimension.smooth w U.hom
  refine ⟨W, j ≫ U.hom, b, inferInstance, ?_, ?_⟩
  · exact relativeDimensionLE_closed_bundle (F.pullback x) hw (V.rank_eq x) j hj
      (exists_outside_of_field_lifts (B := B) (Y := Y) V.proj Z hl t a U.hom ha b j hb)
  · rw [schemeStackMap_comp_eq, closedBundleMap_left]
    exact isTwoCartesian_paste_top hb ha

end HodgeAtoms.Stack
