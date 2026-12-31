module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Etale atlas of the fibre product `Z ×_V U_V` with its projections `p_Z` and a scheme
map `g`, before choosing the flat locus: first step of
`dm_stack_flat_inverse_image_fibre_chart`. No flatness of `f` and no passage to a generic
point is used here. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_chart_atlas"]
theorem flat_inverse_image_fibre_chart_atlas
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hsV : LocallyOfFiniteType sV) :
    ∃ (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p_Z ∧ IsLocallyNoetherian U_Z ∧
      ∃ (sZ : U_Z ⟶ Spec (CommRingCat.of K)), LocallyOfFiniteType sZ ∧
      ∃ (r : StackInGroupoids.Hom (schemeStack U_Z)
          (twoFibreProductStack
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
        (g : U_Z ⟶ U_V),
          IsRepresentableWith (HoldsViaSome @Etale) r ∧
          IsRepresentableWith (HoldsViaSome @Surjective) r ∧
          (∃ (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
            (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g),
            g ≫ sV = sZ) ∧
          LocallyOfFiniteType g ∧ LocallyOfFinitePresentation g := by
  classical
  -- The induced map `Z → V` over `Spec K`.
  let a : StackOver.Hom (Z.W.toStackOver X) (V.W.toStackOver Y) :=
    ClosedSubstack.liftOver Z.W V.W f (by
      intro T w
      exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)
  have hZdm : IsDeligneMumford Z.W.toStack := closedSubstack_is_delignemumford X Z
  have hVdm : IsDeligneMumford V.W.toStack := closedSubstack_is_delignemumford Y V
  have hWdm : IsDeligneMumford (twoFibreProductStack a.left p_V) :=
    dmStackFibreProduct_isDeligneMumford a.left p_V hZdm hVdm
      (schemeStack_isDeligneMumford U_V)
  obtain ⟨U_Z, r, hrE, hrS⟩ := hWdm.exists_etale_atlas
  -- The first projection is representable étale, as a base change of `p_V`.
  have hfstE : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.left p_V) :=
    twoFibreProductFst_isRepresentableWith a.left p_V hpV
  have hpZE : IsRepresentableWith (HoldsViaSome @Etale)
      (r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.left p_V)) :=
    compositionRepresentableEtale r _ hrE hfstE
  -- The scheme map `g : U_Z → U_V` induced by `r` and the second projection.
  let g : U_Z ⟶ U_V := yoneda.preimage
    (homOfStrongTrans (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V)))
  -- `g` is locally of finite type: the fibre product over `U_V` is locally of
  -- finite type (base change of `Z → V`), and this transfers to the atlas `r`.
  have hZlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (Z.W.toStackOver X) := by
    obtain ⟨halg, A, -, hlft⟩ :=
      (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp (closedSubstack_is_finite_type X Z)
    exact (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff _).mpr ⟨halg, A, hlft⟩
  let 𝒲over : StackOver U_V :=
    ⟨twoFibreProductStack a.left p_V,
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V⟩
  have hWover : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒲over :=
    stackBaseChange_locallyOfFiniteType a hZlft hVdm.isAlgebraicStack p_V
  obtain ⟨hWalg, A1, hlft1⟩ :=
    (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff 𝒲over).mp hWover
  have hrSm : IsRepresentableWith (HoldsViaSome @Smooth) r := by
    obtain ⟨h1, h2, h3⟩ := hrE
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T t
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  let A2 : SmoothAtlas 𝒲over.X.toSchPseudofunctor := ⟨U_Z, r, hrSm, hrS⟩
  have hlft2 := finite_type_atlas_lft_transfer 𝒲over hWalg A1 A2 hlft1
  have hg_eq : 𝒲over.atlasStr A2 = g := by
    apply Functor.map_injective yoneda
    show yoneda.map (𝒲over.atlasStr A2) = yoneda.map g
    rw [show yoneda.map g = homOfStrongTrans
      (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V)) from
        yoneda.map_preimage _]
    ext W k
    let φ := homOfStrongTrans (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V))
    change k ≫ φ.app (Opposite.op U_Z) (𝟙 U_Z) = φ.app W k
    have hnat := NatTrans.naturality_apply φ k.op (𝟙 U_Z)
    have hid : (yoneda.obj U_Z).map k.op (𝟙 U_Z) = k := Category.comp_id k
    rw [hid] at hnat
    exact hnat.symm
  have hgLFT : LocallyOfFiniteType g := hg_eq ▸ hlft2
  haveI : LocallyOfFiniteType g := hgLFT
  haveI : LocallyOfFiniteType sV := hsV
  have hsZ : LocallyOfFiniteType (g ≫ sV) := inferInstance
  haveI : LocallyOfFiniteType (g ≫ sV) := hsZ
  have hUnoeth : IsLocallyNoetherian U_Z :=
    LocallyOfFiniteType.isLocallyNoetherian (g ≫ sV)
  haveI : IsLocallyNoetherian U_V := LocallyOfFiniteType.isLocallyNoetherian sV
  have hgLFP : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hgLFT
  have heV : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V) ≅
      schemeStackMap g := by
    rw [schemeStackMap_def,
      show yoneda.map g = homOfStrongTrans
        (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.left p_V)) from
          yoneda.map_preimage _]
    exact (mapNatTransHomOfStrongTransIso _).symm
  exact ⟨U_Z, r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.left p_V), hpZE,
    hUnoeth, g ≫ sV, hsZ, r, g, hrE, hrS, ⟨Iso.refl _, heV, rfl⟩, hgLFT, hgLFP⟩

end HodgeAtoms.Stack
