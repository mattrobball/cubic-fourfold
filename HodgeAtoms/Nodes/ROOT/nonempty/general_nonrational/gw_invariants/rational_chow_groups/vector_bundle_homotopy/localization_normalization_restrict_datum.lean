module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_source_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_source_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_source_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_field
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restricting the normalization `ν̄` of `W̄` along the open cartesian square gives a
normalization datum of `W`, whose source maps to the whole source of `ν̄` and whose square
over `ν̄` and `r` is 2-Cartesian: the source is the 2-fibre product `S̄ ×_{W̄} W`, integral
closure and finiteness commute with this open restriction, and its function field is that
of `W` via `ν̄` and the open identification of `W` inside `W̄`. -/
@[blueprint "localization_normalization_restrict_datum"]
theorem localizationNormalizationRestrictDatum
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    ∃ (ν' : normalizationDatum (Z₀.openComplement X).1 W)
      (π : StackOver.Hom ν'.source (νbar.sourceWhole.W.toStackOver νbar.source)),
      Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
        (π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν'.nu.left) := by
  classical
  -- The shared construction: the source of the restricted datum is the 2-fibre
  -- product `S̄ ×_{W̄} W`, with its two projections.
  let S' : StackOver (Spec (CommRingCat.of K)) := StackOver.twoFibreProduct νbar.nu r
  let ν'nu : StackOver.Hom S' (W.W.toStackOver (Z₀.openComplement X).1) :=
    StackOver.twoFibreProductSnd νbar.nu r
  let πL : StackInGroupoids.Hom S'.X νbar.sourceWhole.W.toStack :=
    νbar.sourceWhole.W.lift (StackOver.twoFibreProductFst νbar.nu r).left
      (fun T w => by rw [νbar.source_is_whole]; trivial)
  let π : StackOver.Hom S' (νbar.sourceWhole.W.toStackOver νbar.source) :=
    StackOver.Hom.mk' πL (fun T x => by
      have h := (StackOver.twoFibreProductFst νbar.nu r).str_app T x
      exact h)
  -- The whole integral substack of the fibre product source: separatedness, finite
  -- type and the DM property from the product lemmas, irreducibility and a fixed
  -- reduced atlas from the child lemmas, and reducedness/dimension for every atlas
  -- by common-cover transfer from the fixed atlas.
  have hWbarWhole := wholeIntegralClosedSubstack X Wbar
  have hWWhole := wholeIntegralClosedSubstack (Z₀.openComplement X).1 W
  have hsepProd := product_separated_dm_stack νbar.nu r
    νbar.sourceWhole.isFiniteType hWbarWhole.isFiniteType hWWhole.isFiniteType
    νbar.sourceWhole.isSeparated hWbarWhole.isSeparated hWWhole.isSeparated
    νbar.sourceWhole.isDeligneMumford hWbarWhole.isDeligneMumford
    hWWhole.isDeligneMumford
  have hftProd := twoFibreProduct_finiteType νbar.nu r
    νbar.sourceWhole.isDeligneMumford hWbarWhole.isDeligneMumford
    hWWhole.isDeligneMumford
    νbar.sourceWhole.isSeparated hWbarWhole.isSeparated hWWhole.isSeparated
    νbar.sourceWhole.isFiniteType hWbarWhole.isFiniteType hWWhole.isFiniteType
  obtain ⟨A0, p0, hp0E, hp0S, hA0red, hA0dim⟩ :=
    localizationNormalizationRestrictSourceAtlas X Z₀ W Wbar νbar r hcart
  have hirrS := localizationNormalizationRestrictSourceIrreducible X Z₀ W Wbar νbar r hcart
  have etale_surj_isReduced_iff : ∀ {U₁ U₂ : Scheme.{u}} (g : U₁ ⟶ U₂) [Etale g]
      [Surjective g], IsReduced U₁ ↔ IsReduced U₂ := by
    intro U₁ U₂ g _ hgS
    constructor
    · intro _
      have hred : ∀ y : U₂, _root_.IsReduced (U₂.presheaf.stalk y) := fun y => by
        obtain ⟨x, rfl⟩ := hgS.surj y
        have hx := isReduced_stalk_of_isReduced U₁ x
        haveI := hx
        exact g.isReduced_stalk_of_flat x
      exact isReduced_of_isReduced_stalk U₂
    · intro _
      exact g.isReduced_of_smooth
  haveI : IsReduced A0 := hA0red
  have hRed : ∀ (A : Scheme.{u})
      (q : StackInGroupoids.Hom (schemeStack A) (ClosedSubstack.top S'.X).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q → IsReduced A := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ :=
      etaleAtlas_common_cover p0 q hp0E hp0S hqE hqS
    haveI : Etale f₁ := hf₁E
    haveI : Surjective f₁ := hf₁S
    haveI : Etale f₂ := hf₂E
    haveI : Surjective f₂ := hf₂S
    exact (etale_surj_isReduced_iff f₂).mp ((etale_surj_isReduced_iff f₁).mpr hA0red)
  have hDim : ∀ (A : Scheme.{u})
      (q : StackInGroupoids.Hom (schemeStack A) (ClosedSubstack.top S'.X).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q →
        topologicalKrullDim A = νbar.sourceWhole.dimension := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ :=
      etaleAtlas_common_cover p0 q hp0E hp0S hqE hqS
    haveI : Etale f₁ := hf₁E
    haveI : Surjective f₁ := hf₁S
    haveI : Etale f₂ := hf₂E
    haveI : Surjective f₂ := hf₂S
    exact (f₂.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite).symm.trans
      ((f₁.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite).trans hA0dim)
  let hsourceWhole : IntegralClosedSubstack S' :=
    { isSeparated := hsepProd.1
      isFiniteType := hftProd
      isDeligneMumford := hsepProd.2
      W := ClosedSubstack.top S'.X
      irreducible := closedSubstackTop_pointsIrreducible
        (ClosedSubstack.top_objects_prop _) hirrS
      etaleAtlas_exists := ⟨A0, p0, hp0E, hp0S⟩
      etaleAtlases_reduced := hRed
      dimension := νbar.sourceWhole.dimension
      dimension_eq_atlas := hDim }
  have hwhole : hsourceWhole.W.objects.prop = ⊤ := ClosedSubstack.top_objects_prop _
  have hnormal : IsNormalDMStack S'.X.toSchPseudofunctor :=
    localizationNormalizationRestrictSourceNormal X Z₀ W Wbar νbar r hcart
  have hfinite : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) ν'nu.left :=
    twoFibreProductSnd_isRepresentableWith νbar.nu.left r.left νbar.finite
  obtain ⟨hopen, hdense, hequiv⟩ :=
    localizationNormalizationRestrictBirational X Z₀ W Wbar νbar r hcart
  obtain ⟨φ, hφ⟩ := localizationNormalizationRestrictField X Z₀ W Wbar νbar r hcart
    hsourceWhole hwhole (StackOver.twoFibreProduct νbar.birationalOpenMap r)
    (StackOver.twoFibreProductSnd νbar.birationalOpenMap r) hopen hdense hequiv
  let ν' : normalizationDatum (Z₀.openComplement X).1 W :=
    { source := S'
      sourceWhole := hsourceWhole
      source_is_whole := hwhole
      nu := ν'nu
      normal := hnormal
      finite := hfinite
      birationalOpen := StackOver.twoFibreProduct νbar.birationalOpenMap r
      birationalOpenMap := StackOver.twoFibreProductSnd νbar.birationalOpenMap r
      birationalOpenImmersion := hopen
      birationalDense := hdense
      birationalProjectionEquivalence := hequiv
      fieldIso := φ
      fieldIso_pullback := hφ }
  refine ⟨ν', π, ?_⟩
  have hlift : ∀ {G Y : StackInGroupoids.{u}} (P : Y.toSchPseudofunctor.ObjectProperty)
      [P.IsClosedUnderMapObj] (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (φ : StackInGroupoids.Hom G Y)
      (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
        P.prop T ((φ.app T).toFunctor.obj w)),
      Pseudofunctor.StrongTrans.vcomp (fullSubstackLift P hStack φ h) P.ι = φ := by
    intro G Y P _ hStack φ h
    cases φ with | mk app nat nn ni nc =>
    simp only [fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
      Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    simp
    change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
    exact Category.comp_id _
  have hπcomp : π.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left =
      (StackOver.twoFibreProductFst νbar.nu r).left := by
    letI : νbar.sourceWhole.W.objects.IsClosedUnderMapObj :=
      νbar.sourceWhole.W.isClosedUnderMapObj
    show Pseudofunctor.StrongTrans.vcomp πL
        (νbar.sourceWhole.W.objects.ι) = _
    exact hlift νbar.sourceWhole.W.objects νbar.sourceWhole.W.isStack _ _
  refine ⟨TwoCartesianSquareAt.mk (stackTwoFibreProductCartesianSquare νbar.nu.left r.left)
    rfl ?_ ?_⟩
  · rw [hπcomp]
    exact HEq.rfl
  · exact HEq.rfl

end HodgeAtoms.Stack
