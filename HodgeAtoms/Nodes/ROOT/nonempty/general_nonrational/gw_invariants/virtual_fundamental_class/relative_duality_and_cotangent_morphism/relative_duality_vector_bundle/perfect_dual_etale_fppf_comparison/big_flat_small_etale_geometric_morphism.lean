module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_etale_site_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_u_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.pointwise_lan_lift_in_sieve
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_u_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_direct_image_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_chart_covers_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_cover_lifting
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

open CategoryTheory Opposite CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w

end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- The geometric morphism from the small étale topos to the supplied big flat topos,
together with the set-level chart direct-image comparison, both induced by the same
left Kan extension of sheafified Yoneda along scheme charts. -/
@[no_expose]
noncomputable def bigFlatSmallEtaleGeometricMorphism
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    Σ g : GeometricMorphism J K,
      g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op := by
  intro X J K p q
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject X) :=
    (bigFlatSmallEtaleSiteLimits F hF hStk _hDM).1
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X) :=
    (bigFlatSmallEtaleSiteLimits F hF hStk _hDM).2
  let u : AlgebraicSpaceEtaleObject X ⥤ Sheaf K (Type 1) :=
    p.leftKanExtension ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type 1))
  haveI : PreservesLimitsOfShape (Discrete WalkingPair) u :=
    (bigFlatSmallULimits F hF hStk site _hDM K rfl).1
  haveI : PreservesLimitsOfShape WalkingCospan u :=
    (bigFlatSmallULimits F hF hStk site _hDM K rfl).2
  haveI : ∀ A : SchemeChartEtaleObjectData X,
      IsIso ((p.leftKanExtensionUnit
        ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type 1))).app A) :=
    fun A => (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit _ _ _).isIso_hom_app
  let hChart : p ⋙ u ≅ (q ⋙ yoneda) ⋙ presheafToSheaf K (Type 1) :=
    (NatIso.ofComponents (fun A => asIso _) (fun {A A'} φ =>
      (p.leftKanExtensionUnit
        ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type 1))).naturality φ)).symm
  haveI : p.IsCoverDense J := schemeChart_coverDense X
  let L := schemeObjectSite X
  have : p.IsCocontinuous L J := bigFlatSmallChartCoverLifting F
  have : q.IsContinuous L K := bigFlatSmallChartContinuous F hF hStk site
  let A := (q ⋙ yoneda) ⋙ presheafToSheaf K (Type 1)
  have lift := pointwiseLan_lift_in_sieve J K L p q u (p.leftKanExtensionUnit A)
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit p A)
  have htop : K.CoversTop q.obj := bigFlatChartCoversTop F hF hStk site _hDM
  have hCover := bigFlatSmallUCovering J K L p q u hChart inferInstance
  obtain ⟨hSieve, hEpi⟩ := hCover (by
      intro Y
      refine ⟨_, htop Y, ?_⟩
      rintro Y' a ⟨e, ⟨f⟩⟩
      exact ⟨e, ⟨(hChart.inv.app e).hom.app (op Y')
        ((toSheafify K (yoneda.obj (q.obj e))).app (op Y') f)⟩⟩) (by
      intro e T hT Y s
      obtain ⟨R, hR, hr⟩ := lift (p.obj e) T hT Y s
      refine ⟨R, hR, fun Z a ha => ?_⟩
      obtain ⟨d, b, hb, t, ht⟩ := hr Z a ha
      exact ⟨p.obj d, b, hb, t, ht⟩) (by
      intro c Y s
      obtain ⟨R, hR, hr⟩ := lift c ⊤ (J.top_mem c) Y s
      refine ⟨R, hR, fun Z a ha => ?_⟩
      obtain ⟨e, b, _, t, ht⟩ := hr Z a ha
      exact ⟨e, b, t, ht⟩)
  exact ⟨f_u J K u hSieve, bigFlatSmallDirectImageComparison J K p q u hSieve hChart⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a Deligne–Mumford stack over an arbitrary scheme base, the fppf-to-étale
comparison is induced by the identity on the stack and its direct image restricts fppf
sheaves to the étale site (Stacks Project, Tags 06TP and 075R). This states the comparison
on the supplied big fppf site and the scheme charts of the small étale site. -/
@[blueprint "big_flat_small_etale_geometric_morphism"]
theorem bigFlatSmallEtaleGeometricMorphism_exists
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∃ g : GeometricMorphism J K,
      Nonempty (g.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) := by
  intro X J K p q
  let g := bigFlatSmallEtaleGeometricMorphism F hF hStk site _hDM
  exact ⟨g.1, ⟨g.2⟩⟩

end HodgeAtoms.Stack
