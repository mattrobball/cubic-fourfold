module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A constant-rank Cartesian module on a Deligne–Mumford stack has a total stack with
projection, zero section, universal section, representing equivalence and rank condition. -/
@[blueprint "bundle_geometry_total_stack"]
theorem bundleGeometry_totalStackExists (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    Nonempty (BundleTotalGeography X hX r E) := by
  let M := bundleSectionSheaf X E
  let sectionStack := cartesianBundleSectionStack X M
  let V := sectionStack.1
  let proj := sectionStack.2.1
  let zero := sectionStack.2.2
  have hrepM := cartesianBundleSectionStack_represents X M
  rw [bundleSectionSheaf_obj] at hrepM
  obtain ⟨univ, hrepr, hproj_zero, hzero_univ⟩ := hrepM
  have hDM : IsDeligneMumford V := by
    let fields : BundleTotalGeographyFields X E := ⟨V, proj, univ, hrepr⟩
    obtain ⟨A⟩ := hX.isAlgebraicStack.nonempty_smoothAtlas
    obtain ⟨Rsm, -⟩ := bundle_spaceRep_of_fields fields A.U A.map
    let csm := Rsm.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst proj A.map)
    have hcsm : IsRepresentableWith (HoldsViaSome @Smooth) csm :=
      Rsm.firstProjection_isRepresentableWith V.isGroupoid A.isSmooth
    have hcsmS : IsRepresentableWith (HoldsViaSome @Surjective) csm :=
      Rsm.firstProjection_isRepresentableWith V.isGroupoid A.isSurjective
    obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨Rsm.space, Rsm.isAlgebraicSpace⟩
    have halg : IsAlgebraicStack V := SmoothAtlas.isAlgebraicStack V
      ⟨W, w.vcomp csm, compositionRepresentableEtaleSmooth w csm hwE hcsm,
        compositionRepresentableSurjective w csm hwE hwS hcsmS⟩
    obtain ⟨U, p, hpE, hpS⟩ := hX.exists_etale_atlas
    obtain ⟨Ret, -⟩ := bundle_spaceRep_of_fields fields U p
    let cet := Ret.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst proj p)
    have hcet : IsRepresentableWith (HoldsViaSome @Etale) cet :=
      Ret.firstProjection_isRepresentableWith V.isGroupoid hpE
    have hcetS : IsRepresentableWith (HoldsViaSome @Surjective) cet :=
      Ret.firstProjection_isRepresentableWith V.isGroupoid hpS
    obtain ⟨W2, w2, hw2E, hw2S⟩ := algebraicSpace_hasEtaleAtlas ⟨Ret.space, Ret.isAlgebraicSpace⟩
    exact ⟨halg, ⟨W2, w2.vcomp cet, compositionRepresentableEtale w2 cet hw2E hcet,
      compositionRepresentableSurjective w2 cet hw2E hw2S hcetS⟩⟩
  exact ⟨
    { total_is_dm := hDM
      proj_zero := hproj_zero
      rank_const := fun x => (FiniteLocallyFreeSheaf.isConstantRank_iff (E.pullback x) r).mpr (hE x)
      universal := univ
      represents := by
        change (sectionElementsPrecomp (map proj).op
          (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) univ).IsEquivalence
        rw [sectionElementsPrecomp_def]
        exact hrepr
      zero_universal := hzero_univ }⟩

end HodgeAtoms.Stack
