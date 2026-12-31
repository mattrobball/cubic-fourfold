module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.proper_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Descent
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- First geometric step for `dmAtlasSchemeProjectionGeometry`: a space representation whose
representing presheaf is a scheme gives the scheme-stack equivalence over the atlas, with the
projection 2-isomorphism for `k := yoneda.preimage (d.inv ≫ R.toBase)`. -/
private theorem atlasProjection_schemeEquivalence
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (T : SmoothAtlas S.toSchPseudofunctor)
    {U : Scheme.{u}} (R : SpaceRep f T.map) (d : R.space ≅ yoneda.obj U) :
    ∃ e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
        (twoFibreProductStack f T.map).toSchPseudofunctor,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U).toSchPseudofunctor)
        (G := (schemeStack T.U).toSchPseudofunctor))
        (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map))
        (schemeStackMap (yoneda.preimage (d.inv ≫ R.toBase)))) := by
  let η : (schemeStack U).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    ofPresheafHom d.inv
  have ηeqv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (η.app a).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj U).obj b ≃ R.space.obj b := (d.symm.app b).toEquiv
    exact
      { faithful := ⟨by
          intro X Y f g _
          rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq R.space (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (η.app a).toFunctor.IsEquivalence := ηeqv
  let e₁ := η.equivalenceOfIsEquivalence
  let e := e₁.trans R.bicategoricalEquivalence
  have hmap : CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (d.inv ≫ R.toBase) =
      schemeStackMap (yoneda.preimage (d.inv ≫ R.toBase)) := by
    rw [schemeStackMap_def, Functor.map_preimage]
  refine ⟨e, ⟨?_⟩⟩
  exact (Bicategory.associator η R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map)) ≪≫
    Bicategory.whiskerLeftIso η R.bicategoricalEquivalenceToBase ≪≫
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp d.inv R.toBase).symm ≪≫
    eqToIso hmap

/-- The fibre product of a proper representable map with a compact quasi-separated
smooth atlas has a compact quasi-separated scheme model over the atlas. -/
@[blueprint "dm_atlas_scheme_projection_geometry"]
theorem dmAtlasSchemeProjectionGeometry
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_Xcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_Scompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_Xdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_Sdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (T : SmoothAtlas S.toSchPseudofunctor)
    [CompactSpace T.U] [QuasiSeparatedSpace T.U] :
    ∃ (U : Scheme.{u})
      (e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
        (twoFibreProductStack f T.map).toSchPseudofunctor)
      (k : U ⟶ T.U)
      (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U).toSchPseudofunctor)
        (G := (schemeStack T.U).toSchPseudofunctor))
        (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map)) (schemeStackMap k))
      (hP : IsDeligneMumford (twoFibreProductStack f T.map)),
      CompactSpace U ∧ QuasiSeparatedSpace U ∧ IsProper k ∧ Flat k ∧
        LocallyOfFinitePresentation k := by
  obtain ⟨R, U, ⟨d⟩⟩ := _hscheme T.U T.map
  obtain ⟨e, ⟨a⟩⟩ := atlasProjection_schemeEquivalence f T R d
  set k : U ⟶ T.U := yoneda.preimage (d.inv ≫ R.toBase) with hkdef
  have hkmap : yoneda.map k = d.inv ≫ R.toBase := by
    rw [hkdef]; exact yoneda.map_preimage _
  have hP : IsDeligneMumford (twoFibreProductStack f T.map) :=
    dmStackFibreProduct_isDeligneMumford f T.map hX hS (schemeStack_isDeligneMumford T.U)
  -- Transfer any other space representation to the chosen scheme representation.
  have transfer : ∀ (R' : SpaceRep f T.map),
      ∃ ψ : R'.space ≅ yoneda.obj U, ψ.hom ≫ yoneda.map k = R'.toBase := by
    intro R'
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso R' R
    refine ⟨φ ≪≫ d, ?_⟩
    rw [hkmap, Iso.trans_hom]
    simp only [Category.assoc, ← Category.assoc d.hom d.inv R.toBase, Iso.hom_inv_id,
      Category.id_comp]
    exact hφ
  have hproperk : IsProper k := by
    obtain ⟨Rp, hRp⟩ := _hproper.2.2 T.U T.map
    obtain ⟨ψ, hψ⟩ := transfer Rp
    exact normalizationGenericFibre_space_scheme_proper_yoneda k
      ((isProperHom_iff_of_iso ψ hψ).mp hRp)
  haveI : IsProper k := hproperk
  -- An étale presentation of another representation descends the property along `k`.
  have descendE : ∀ (P : MorphismProperty Scheme.{u}) (R' : SpaceRep f T.map),
      HoldsViaSome P R'.toBase →
        ∃ (W : Scheme.{u}) (e' : W ⟶ U), Etale e' ∧ Surjective e' ∧ P (e' ≫ k) := by
    intro P R' hR'
    obtain ⟨ψ, hψ⟩ := transfer R'
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R'.toBase).mp hR'
    set e' : π.U ⟶ U := yoneda.preimage (π.a ≫ ψ.hom) with he'def
    have he'map : yoneda.map e' = π.a ≫ ψ.hom := by
      rw [he'def]; exact yoneda.map_preimage _
    have ha : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map e') := by
      rw [he'map]; exact π.isEtaleAtlas.comp_iso ψ
    obtain ⟨he_tale, he_surj⟩ :=
      (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff e').mp ha
    refine ⟨π.U, e', he_tale, he_surj, ?_⟩
    have hcomp : e' ≫ k = yoneda.preimage (π.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      have e1 : yoneda.map (e' ≫ k) = π.a ≫ R'.toBase := by
        rw [Functor.map_comp, he'map, Category.assoc, hψ]
      rw [e1, yoneda.map_preimage (π.a ≫ R'.toBase)]
    rw [hcomp]; exact hπ
  have hflat : Flat k := by
    obtain ⟨Rf, hRf⟩ := _hflat.2.2 T.U T.map
    obtain ⟨W, e', he_tale, he_surj, hcomp⟩ := descendE _ Rf hRf
    haveI : Etale e' := he_tale
    haveI : Surjective e' := he_surj
    haveI : Flat (e' ≫ k) := hcomp
    exact Stacks.AlgebraicGeometry.flat_of_comp_of_surjective_flat e' k
  have hfpk : LocallyOfFinitePresentation k := by
    obtain ⟨Rl, hRl⟩ := _hfp.2.2 T.U T.map
    obtain ⟨W, e', he_tale, he_surj, hcomp⟩ := descendE _ Rl hRl
    haveI : Etale e' := he_tale
    haveI : Surjective e' := he_surj
    haveI : LocallyOfFinitePresentation (e' ≫ k) := hcomp
    exact Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp_of_fppf e' k
  exact ⟨U, e, k, a, hP, Stacks.AlgebraicGeometry.compactSpace_of_isProper k, Stacks.AlgebraicGeometry.quasiSeparatedSpace_of_isProper k,
    hproperk, hflat, hfpk⟩

end HodgeAtoms.Stack
