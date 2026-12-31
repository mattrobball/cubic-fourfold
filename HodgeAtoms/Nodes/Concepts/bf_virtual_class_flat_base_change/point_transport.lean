module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childB_realizedCone
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.realized_chart_of_realization
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.cone_transport
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.cone_transport.points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.obstruction
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.gradingHypotheses
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.bigFlatSite
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.realizes_obstruction_theory_cone_embedding_of_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjects
import StacksFrontier.Homology.Injectives.DerivedCategory.Existence
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.model_criterion

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

/-- A two-term presentation from its parts. -/
abbrev GlobalTwoTermPresentation.of {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {Y₁ Y₀ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (d : Y₁ ⟶ Y₀)
    (hY₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₁)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₀)
    {E : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (ι : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ≅ E) :
    GlobalTwoTermPresentation X hX E where
  neg := Y₁
  zero := Y₀
  differential := d
  neg_locallyFree := hY₁
  zero_locallyFree := hY₀
  iso := ι

/-- Values of an abelian presheaf at equal objects, compared along a map. -/
theorem presheaf_map_eq_of_heq {C : Type*} [Category* C] (D : Cᵒᵖ ⥤ AddCommGrpCat.{1}) {W V V' : C} (h : V = V')
    (g : W ⟶ V) (k : W ⟶ V') (hk : g ≫ eqToHom h = k) {b : D.obj (op V)} {b' : D.obj (op V')} (hb : HEq b b') :
    D.map g.op b = D.map k.op b' := by
  subst h
  obtain rfl := eq_of_heq hb
  rw [← hk, eqToHom_refl, Category.comp_id]

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "Mod'(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

set_option backward.isDefEq.respectTransparency false in
/-- A marked presentation of the obstruction arrow on an equivalent slice gives a cone in the
specified quotient. Membership at every bundle point is detected by the covering sieve of its
section restricted along the counit of the equivalence for any covering family of conormal
frames on the slice. -/
theorem exists_cone_pointCriterion_core {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) {r₁ : ℕ}
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
    [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase)
    (hM : IsSeparatedDMFiniteType (StackOver.ofSlice F hF hStk))
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (f : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X) (A : RelativeDmCotangentPresentation f)
    (K : DerivedCategory (Mod'((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))
    (φ : K ⟶ A.cotangentObject hM.1 hB)
    (P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1 K)
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom M₀)) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom M₁)) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom δ)) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))))
    (Rz : RealizesObstructionTheoryConeEmbedding.{0, 0} hB F hF hStk site f hM.1 a A K φ) :
    ∃ (τ : Pseudofunctor.CoGrothendieck.map e.inv ⋙ Pseudofunctor.CoGrothendieck.map e.hom ≅
          𝟭 X.X.toSchPseudofunctor.CoGrothendieck)
      (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X),
      (∀ x, (τ.hom.app x).base = 𝟙 x.base) ∧ cone.p = Q.ambientProj ∧
      BfConeQuotientChartOnSlice.{0, 0} (X := X) (B := B) (F := F) (hF := hF) (hStk := hStk)
        site hX hB hM e.inv overBase f a A K φ P cone V₁ ((Q.bundleEq ▸ Q.quotient).left) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart f) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback e.hom M₁).carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hM.1 hB A P.differential (P.iso.hom ≫ φ)
          (stackFiniteLocallyFree_pullback e.hom M₁) b₁ c w s)
        (_ : ∀ x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (stackFiniteLocallyFree_pullbackMap e.hom δ) Good
              ((Pseudofunctor.CoGrothendieck.map e.inv).obj ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
              (M₁.carrier.val.map (τ.hom.app ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y)).op
                (V₁.universal.1 (op y))) ∈
            Scheme.fppfTopology y.base := by
  obtain ⟨qMap, hq⟩ : ∃ q : StackInGroupoids.Hom V₁.total Q.ambient.X,
      q = (Q.bundleEq ▸ Q.quotient).left := ⟨_, rfl⟩
  rw [← hq]
  have hP := isPicardStackOf_of_eq _ (ddpm_dmStackDualPicard_eq_picardStackOfDerivedComplex F hF hStk site hM.1
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hM.1) K)
  have hv := isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos F hF hStk site hM.1
  obtain ⟨c, hc⟩ := exists_isFlatSectionComparison F hF hStk site hM.1
  obtain ⟨Ecal, image, model, ⟨hModel⟩, hR, hcrit⟩ := exists_model_pointCriterion_of_chart F hF hStk site hB f
    hM.1 a A P φ Rz hP c hc (stackFiniteLocallyFree_pullbackMap e.hom δ) b₀ b₁ hb
    (chart_picardPointClass_iff_local_lift F hF hStk site hB f hM.1 a A P φ)
  obtain ⟨τ, c₀, c₁, hτ, hd, hlin, hval₀⟩ := exists_dualSections_of_flatComparison F hF hStk site hM.1 c hc e δ _ b₀ b₁ hb
  obtain ⟨realization, hclass⟩ := exists_realization_class F hF hStk site hM.1 P hP
  obtain ⟨w, cell, toEcal, htoEcal, hOver, hchart, comparison, chart, s, hSource, hTr, hcomp, hvals, hModel', sq, hsq⟩ :=
    exists_realized_chart_of_realization site Q hM _ hv _ Ecal image model hModel P e qMap hq realization c₀ c₁ hd hlin
  obtain ⟨cone, hp, hgr, hpt⟩ := exists_subcone_of_equivalence_points hX e overBase image Q.ambientProj w
    cell V₁.proj qMap (IsConePresentationChart site hM (bigFlatToSmallEtaleRingedTopos F hF hStk site hM.1) _ Ecal
      image model P (Y := X.X) (hY := hX) e.inv (r := r₁) (module := M₁) V₁) toEcal htoEcal hOver hchart
  refine ⟨τ, cone, hτ, hp, bfConeQuotientChartOnSlice_ofRealizesConeEmbedding site hX hB hM e.inv
    overBase _ a A _ φ P cone V₁ _ (hR _ hgr), fun Good hG hcof y => ?_⟩
  have hcl := hclass comparison.hom chart hTr hcomp _ s sq y _ rfl
  have hval := (presheaf_map_eq_of_heq _ (Functor.congr_obj hSource y) _ _ (hsq y) (hvals y)).trans
    (congrArg _ (hval₀ ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y))))
  refine (hpt y).trans (hcrit Good hG hcof hModel' ((Pseudofunctor.CoGrothendieck.map toEcal).obj y)
    ((Pseudofunctor.CoGrothendieck.map e.inv).obj ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
    (totalModificationComponent hOver y)
    (M₁.carrier.val.map (τ.hom.app ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y)).op (V₁.universal.1 (op y)))
    ?_)
  rw [flatDualSection_apply]
  exact (congrArg (IsDualSectionClass F hF hStk site hM.1 P _ _) hval).mp hcl

set_option backward.isDefEq.respectTransparency false in
/-- Given a realization on an equivalent slice and local lifts of embedding charts to chart squares,
the cone in the specified quotient has the covering sieve criterion for all covering families of
conormal frames on the original stack. -/
theorem exists_cone_pointCriterion_of_quotientPart {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB) {r₁ : ℕ}
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    {Y₁ Y₀ : Mod'(X.X.toSchPseudofunctor)} (d : Y₁ ⟶ Y₀)
    (hY₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₁)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₀)
    (ι : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y₀.dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ Y₁.dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
    [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase)
    (hM : IsSeparatedDMFiniteType (StackOver.ofSlice F hF hStk))
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation
      (show StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X from e.hom ≫ p.left))
    (square : e.hom ≫ p.left ≅ (e.hom ≫ p.left) ≫ 𝟙 B.X.toSchPseudofunctor)
    (φ : (dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution) ⟶ A.cotangentObject hM.1 hB)
    (hφ : φ = (dmStackDerivedPullback e.hom hX hM.1).map E.morphism ≫
      (RelativeDmCotangentDescent hX hM.1 hB hB p.left (e.hom ≫ p.left) e.hom (𝟙 B.X.toSchPseudofunctor) square
        E.presentation A).val)
    (Rz : RealizesObstructionTheoryConeEmbedding.{0, 0} hB F hF hStk site (e.hom ≫ p.left) hM.1 a A
      ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution)) φ)
    (charts : ∀ (W : RelativeConeEmbeddingChart p.left) (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map e.hom).obj x ⟶ W.point),
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ (W' : RelativeConeEmbeddingChart (e.hom ≫ p.left)) (sq : RelativeChartSquare (g := e.hom)
            (i := 𝟙 B.X.toSchPseudofunctor) square W W')
          (φ' : restrictPoint x f ⟶ W'.point), (Pseudofunctor.CoGrothendieck.map e.hom).map φ' ≫ sq.pointMap =
            (Pseudofunctor.CoGrothendieck.map e.hom).map (restrictPointMap x f) ≫ φ) :
    ∃ (P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1
        ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution)))
      (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X), cone.p = Q.ambientProj ∧
      BfConeQuotientChartOnSlice.{0, 0} (X := X) (B := B) (F := F) (hF := hF) (hStk := hStk)
        site hX hB hM e.inv overBase (e.hom ≫ p.left) a A
        ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution)) φ
        P cone V₁ ((Q.bundleEq ▸ Q.quotient).left) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX hB E.presentation d (ι.hom ≫ E.morphism) M₁ dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  let PX : GlobalTwoTermPresentation X.X hX (DerivedCategory.Q.obj E.resolution) := .of hX d hY₁ hY₀ ι
  let T := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism e.hom hX hM.1)
  let P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1
      ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution)) :=
    .of hM.1 (T.map d) (modulePullback_preserves_isFiniteLocallyFree _ hY₁)
      (modulePullback_preserves_isFiniteLocallyFree _ hY₀) (pullbackPresentationIso e.hom hX hM.1 PX)
  let b₀ := dualTermIso hX hM.1 e.hom M₀ Y₀ hY₀ dualIso₀
  let b₁ := dualTermIso hX hM.1 e.hom M₁ Y₁ hY₁ dualIso₁
  have hb := dualTermIso_compatibility hX hM.1 e.hom δ hY₀ hY₁ d dualIso₀ dualIso₁ dualIsoEq
  obtain ⟨τ, cone, hτ, hp, hchart, hcrit⟩ := exists_cone_pointCriterion_core hX hB M₁ M₀ δ V₁ Q site e overBase hM a
    (e.hom ≫ p.left) A _ φ P b₀ b₁ hb Rz
  refine ⟨P, cone, hp, hchart, fun Good hG hcof y => ?_⟩
  subst hφ
  let z := (Pseudofunctor.CoGrothendieck.map V₁.proj).obj y
  refine (hcrit (SquareFrame (N := M₁) square Good) ?_ (exists_squareFrame charts Good hcof) y).trans
    ((conePointSieve_square_iff charts δ Good
      ((Pseudofunctor.CoGrothendieck.map e.inv).obj z)
      (M₁.carrier.val.map (τ.hom.app z).op (V₁.universal.1 (op y)))).trans ?_)
  case refine_2 =>
    have H := conePointSieve_pullback (δ := δ) (Good := Good) (τ.hom.app z) (V₁.universal.1 (op y))
    rw [hτ] at H
    exact iff_of_eq (congrArg (fun R => R ∈ Scheme.fppfTopology y.base)
      (H.trans (Sieve.pullback_id (S := conePointSieve δ Good z (V₁.universal.1 (op y))))))
  intro c n w' s' hG₁
  obtain ⟨W, sq, w, s, hG₀, rfl, rfl⟩ := squareFrame_iff.1 hG₁
  exact IsConormalFrame.map_square hX hM.1 hB hB E.presentation A PX E.morphism M₁ dualIso₁ sq w s (hG _ _ _ _ hG₀)

end

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

variable {K : Type} [Field K]
local notation "S" => Spec (CommRingCat.of K)
set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))
set_option backward.isDefEq.respectTransparency false in
/-- For a separated finite type Deligne–Mumford source over a smooth algebraic base with the cone
hypotheses and a specified equivalent slice, the prescribed quotient has a realized cone with
the covering sieve criterion on all test schemes. -/
theorem exists_realizedCone_pointCriterion_of_slice
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ} (h : E.ConeHypotheses hX hB p r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    {Y₁ Y₀ : Mod(X.X.toSchPseudofunctor)} (d : Y₁ ⟶ Y₀)
    (hY₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₁)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₀)
    (ι : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      E.presentation.cotangentObject hX.1 hB.1) (hψ : ι.hom ≫ E.morphism = ψ)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y₀.dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ Y₁.dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (_hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (g : StackOver.Hom (StackOver.ofSlice F hF hStk) X)
    (hg : g.left.IsFiberwiseEquiv) :

    ∃ cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X, cone.p = Q.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁ (Q.bundleEq ▸ Q.quotient).left ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ M₁ dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  subst hψ
  have : ∀ a, (g.left.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff g.left).mp hg a.as.unop
  let e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.X.toSchPseudofunctor := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence g.left
  have he : e.hom = g.left := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom g.left
  have heFib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := (StackOver.ofSlice F hF hStk).X) (Y := X.X) e.hom := by
    rw [he]
    exact hg
  have hgw : (Pseudofunctor.StrongTrans.vcomp g.left X.toBase) =
      (StackOver.ofSlice F hF hStk).toBase := Over.w g
  have overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase :=
    eqToIso (show e.inv ≫ (StackOver.ofSlice F hF hStk).toBase = e.inv ≫ (e.hom ≫ X.toBase) by
        rw [he]
        exact congrArg (fun k => e.inv ≫ k) hgw.symm) ≪≫
      (α_ e.inv e.hom X.toBase).symm ≪≫
      Bicategory.whiskerRightIso e.counit X.toBase ≪≫
      Bicategory.leftUnitor (a := X.X.toSchPseudofunctor)
        (b := (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor) X.toBase
  have hM : DM (StackOver.ofSlice F hF hStk) := by
    have hinv : ∀ b : Scheme.{0}ᵒᵖ, (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
      rw [show e.inv = (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence g.left).inv from rfl,
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      exact Functor.isEquivalence_inv _
    let g' : StackOver.Hom X (StackOver.ofSlice F hF hStk) :=
      StackOver.Hom.mk' e.inv (fun T x =>
        Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
          ((CategoryTheory.Cat.Hom.toNatIso
            (CategoryTheory.Pseudofunctor.StrongTrans.isoApp overBase
              (LocallyDiscrete.mk (op T)))).hom.app x))
    have h := isSeparatedDMFiniteType_of_isFiberwiseEquiv g'
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff g'.left).mpr (fun T => hinv (op T))) hX
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hw : (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp e.hom p.left)
      B.toBase) = (StackOver.ofSlice F hF hStk).toBase := by
    rw [he]
    exact Over.w (g ≫ p)
  obtain ⟨⟨site, hAb⟩⟩ := exists_stackBigFlatSite_and_hasDerivedCategory hF
  obtain ⟨⟨hC, hSh, hW⟩⟩ := stackBigFlatSite_instances hF site
  have := hC
  have := hSh
  have := hW
  let := hAb
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) := by
    have : IsGrothendieckAbelian.{1} (SheafOfModules.{1} (ringCatSheaf
        (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) :=
      Stacks.SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
    exact Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{1} _
  obtain ⟨a⟩ := hB.1.nonempty_smoothAtlas
  let A : RelativeDmCotangentPresentation
      (show StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X from e.hom ≫ p.left) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hM.1 hB.1 a
  obtain ⟨hbase, finiteX⟩ := sliceModel_baseChange (M := StackOver.ofSlice F hF hStk)
    (e.hom ≫ p.left) hw hM.1 hM.2.2 hB.1
  have joint := dmToArtin_relativeConeEmbeddingCharts (X := (StackOver.ofSlice F hF hStk).X)
    hM.1 hB.1 (e.hom ≫ p.left) (fun T t => (hbase T t).2)
  obtain ⟨h0, hm1, hperf⟩ :=
    sliceModel_pulledObstructionArrow hX hB p E h.ranks hM e heFib hw A
  have R := realizesObstructionTheoryConeEmbedding_of_perfect.{0, 0} (Base := S) B hB.1
    hB.2.1 (smoothAlgebraicStackOfDimension_isLocallyOfFiniteTypeStack hB) F hF hStk site
    (e.hom ≫ p.left) (eqToIso hw) hbase finiteX joint hM.1 a A
    _ hperf _ h0 hm1
  let f : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X := e.hom ≫ p.left
  let square : e.hom ≫ p.left ≅ f ≫ 𝟙 B.X.toSchPseudofunctor := (Bicategory.rightUnitor (a := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) f).symm
  have hid : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 B.X.toSchPseudofunctor) :=
    isRepresentableEtale_of_isFiberwiseEquiv (𝟙 B.X)
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T =>
        inferInstanceAs (𝟭 (B.X.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence)
  have lift := isRepresentableEtale_lift_of_etale p.left (𝟙 B.X) e.hom f square
    (isRepresentableEtale_of_isFiberwiseEquiv e.hom heFib) hid
  have charts := exists_chartSquare_point_of_flat lift (isRepresentableFlat_of_isRepresentableEtale hid)
  obtain ⟨P, cone, hp, hchart, hcrit⟩ := exists_cone_pointCriterion_of_quotientPart hX.1 hB.1 p E M₁ M₀ δ
    d hY₁ hY₀ ι dualIso₀ dualIso₁ dualIsoEq V₁ Q site e overBase hM a A square _ rfl R charts
  exact ⟨cone, hp, bfConeRealizesObstructionArrow_of_sliceModel hX.1 hB.1 p E cone V₁
    (Q.bundleEq ▸ Q.quotient).left site e overBase hM a A P hchart, hcrit⟩

end HodgeAtoms.Stack
