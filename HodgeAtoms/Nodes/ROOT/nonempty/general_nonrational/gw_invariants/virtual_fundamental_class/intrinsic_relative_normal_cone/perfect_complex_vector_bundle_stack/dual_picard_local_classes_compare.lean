module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import Mathlib.CategoryTheory.Localization.LocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_after_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_total_left_pullback_monoidal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_ringed_upgrade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison
import StacksFrontier.CategoryTheory.Sites.SliceTopos.RelocalizationSheafTopoi
import StacksFrontier.CategoryTheory.Sites.SlicePost.MorphismOfSites
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.SectionRelocalizationFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_two_term_free_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_slice_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_free_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

universe u

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
/-- Chart-slice square from a section: slice projections, a slice ringed morphism
lying over the given ringed-topos morphism, and an invertible 2-morphism
identifying the two composites. -/
private theorem dualPicardChartSliceSquareAux
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type (u + 1))] [HasSheafify K (Type (u + 1))]
    (U : C) (V : D)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u + 1}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective (Type (u + 1))] [K.WEqualsLocallyBijective (Type (u + 1))]
    [((Over.forget U).sheafPushforwardContinuous (Type (u + 1)) (J.over U) J).IsRightAdjoint]
    [((Over.forget V).sheafPushforwardContinuous (Type (u + 1)) (K.over V) K).IsRightAdjoint]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    (pHat : (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V) ⟶
      φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U))) :
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over U))
      (rFl : Sheaf.RingedToposMorphism S (S.over V))
      (ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt ψ) (Sheaf.RingedToposMorphism.comp φ rFl))
      (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)
      (hStructFl :
        (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          rFl.geometric).hom.app S ≫
          (sheafCompose (K.over V) (forget CommRingCat.{u + 1})).map rFl.structureMap =
        eFl.hom.app ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)),
      Nonempty (Sheaf.modulePullback R (R.over U) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) U) ∧
      Nonempty (Sheaf.modulePullback S (S.over V) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf S) V) := by
  obtain ⟨rEt, eEt, _tEt, hRingEt, _hSecEt, ⟨hModEt⟩⟩ :=
    sliceProjectionRingedMorphism R U
  obtain ⟨rFl, eFl, _tFl, hRingFl, _hSecFl, ⟨hModFl⟩⟩ :=
    sliceProjectionRingedMorphism S V
  let eA := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U)
    (J)).asEquivalence
  let eB := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V)
    K).asEquivalence
  let Ls : Over ((presheafToSheaf (J) (Type (u + 1))).obj
      (yoneda.obj U)) ⥤
      Over ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)) :=
    Over.post φ.geometric.L ⋙ Over.pullback pHat
  let adjPull : Over.pullback pHat ⊣ (Over.pullback pHat).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint _
  let Rs : Over ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)) ⥤
      Over ((presheafToSheaf (J) (Type (u + 1))).obj
        (yoneda.obj U)) :=
    (Over.pullback pHat).rightAdjoint ⋙
      (Over.post φ.geometric.R ⋙ Over.pullback (φ.geometric.adj.unit.app _))
  have hAdjOver : Ls ⊣ Rs :=
    (Over.postAdjunctionLeft φ.geometric.adj).comp adjPull
  have hFlP : PreservesFiniteLimits φ.geometric.L := φ.geometric.preservesFiniteLimits
  letI := hFlP
  haveI : PreservesFiniteLimits Ls :=
    comp_preservesFiniteLimits (Over.post φ.geometric.L) (Over.pullback pHat)
  let ψGeom : GeometricMorphism ((J).over U)
      (K.over V) :=
    { L := eA.functor ⋙ Ls ⋙ eB.inverse
      R := eB.functor ⋙ Rs ⋙ eA.inverse
      adj := (eA.toAdjunction.comp hAdjOver).comp eB.symm.toAdjunction }
  haveI : PreservesFiniteLimits ψGeom.L := inferInstance
  let Uhat := (presheafToSheaf (J) (Type (u + 1))).obj
    (yoneda.obj U)
  let Vhat := (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)
  let sqOver : Over.star Uhat ⋙ Ls ≅ φ.geometric.L ⋙ Over.star Vhat :=
    Functor.isoWhiskerRight (Stacks.CategoryTheory.starCompOverPostIso φ.geometric.L Uhat)
      (Over.pullback pHat) ≪≫
      Functor.isoWhiskerLeft φ.geometric.L (Over.starPullbackIsoStar pHat)
  let s1 : rEt.geometric.L ⋙ ψGeom.L ≅ (J.overPullback (Type (u + 1)) U) ⋙ ψGeom.L :=
    Functor.isoWhiskerRight eEt ψGeom.L
  let s2 : (J.overPullback (Type (u + 1)) U) ⋙ ψGeom.L ≅
      (Over.star Uhat ⋙ Ls) ⋙ eB.inverse :=
    Functor.isoWhiskerRight
      (Stacks.CategoryTheory.OverShriek.starCompSheafFunctorToOverIso J U).symm
      (Ls ⋙ eB.inverse)
  let s3 : (Over.star Uhat ⋙ Ls) ⋙ eB.inverse ≅
      (φ.geometric.L ⋙ Over.star Vhat) ⋙ eB.inverse :=
    Functor.isoWhiskerRight sqOver eB.inverse
  let s4 : (φ.geometric.L ⋙ Over.star Vhat) ⋙ eB.inverse ≅
      φ.geometric.L ⋙ ((K.overPullback (Type (u + 1)) V ⋙ eB.functor) ⋙ eB.inverse) :=
    Functor.isoWhiskerLeft φ.geometric.L
      (Functor.isoWhiskerRight
        (Stacks.CategoryTheory.OverShriek.starCompSheafFunctorToOverIso K V) eB.inverse)
  let s5 : φ.geometric.L ⋙ ((K.overPullback (Type (u + 1)) V ⋙ eB.functor) ⋙ eB.inverse) ≅
      φ.geometric.L ⋙ K.overPullback (Type (u + 1)) V :=
    Functor.isoWhiskerLeft φ.geometric.L
      (Functor.isoWhiskerLeft (K.overPullback (Type (u + 1)) V) eB.unitIso.symm ≪≫
        Functor.rightUnitor _)
  let s6 : φ.geometric.L ⋙ K.overPullback (Type (u + 1)) V ≅
      φ.geometric.L ⋙ rFl.geometric.L :=
    Functor.isoWhiskerLeft φ.geometric.L eFl.symm
  let alphaIso : rEt.geometric.L ⋙ ψGeom.L ≅ φ.geometric.L ⋙ rFl.geometric.L :=
    s1 ≪≫ s2 ≪≫ s3 ≪≫ s4 ≪≫ s5 ≪≫ s6
  let alphaGeoIso : GeometricMorphism.Iso
      (GeometricMorphism.comp rEt.geometric ψGeom)
      (GeometricMorphism.comp φ.geometric rFl.geometric) :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage alphaIso
  obtain ⟨sliceStructureMap, hStruct⟩ :=
    chartSliceRingedUpgrade R S φ U V rEt rFl eEt eFl hRingEt hRingFl ψGeom alphaGeoIso
  let ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V) :=
    ⟨ψGeom, sliceStructureMap⟩
  have hStructure' :
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        alphaGeoIso).hom.app R ≫
          (Sheaf.RingedToposMorphism.comp φ rFl).structureMap =
        (Sheaf.RingedToposMorphism.comp rEt ψ).structureMap := by
    exact hStruct
  let square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt ψ)
      (Sheaf.RingedToposMorphism.comp φ rFl) :=
    ⟨alphaGeoIso, hStructure'⟩
  exact ⟨rEt, rFl, ψ, square, eFl, hRingFl, ⟨hModEt⟩, ⟨hModFl⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- An fppf covering sieve contains a jointly surjective family of flat maps locally of
finite presentation, indexed in the universe of the schemes. -/
private theorem dualPicardFppfFamily {X : Scheme.{0}} {T : Sieve X}
    (hT : T ∈ Scheme.fppfTopology X) :
    ∃ (I : Type) (Y : I → Scheme.{0}) (f : ∀ i, Y i ⟶ X),
      (∀ i, Flat (f i) ∧ LocallyOfFinitePresentation (f i)) ∧
      (∀ x : X, ∃ (i : I) (y : Y i), f i y = x) ∧ ∀ i, T (f i) := by
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}).IsMultiplicative :=
    { id_mem := fun X => ⟨inferInstanceAs (Flat (𝟙 X)),
        inferInstanceAs (LocallyOfFinitePresentation (𝟙 X))⟩
      comp_mem := fun f g hf hg => by
        obtain ⟨_, _⟩ := hf
        obtain ⟨_, _⟩ := hg
        exact ⟨inferInstanceAs (Flat (f ≫ g)),
          inferInstanceAs (LocallyOfFinitePresentation (f ≫ g))⟩ }
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff
    (P := @Flat ⊓ @LocallyOfFinitePresentation)).mp hT
  exact ⟨𝒰.I₀, 𝒰.X, 𝒰.f, fun i => Scheme.Cover.map_prop 𝒰 i,
    fun x => Scheme.Cover.exists_eq 𝒰 x, fun i => h𝒰 _ _ (Presieve.ofArrows.mk i)⟩

/-- Every covering sieve of a big flat test object contains a covering family with
affine underlying schemes, indexed in universe `0`. -/
private theorem dualPicardAffineRefinement
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (W : AsSmall.{1} F.CoGrothendieck) (T : Sieve W) (hT : T ∈ FlatTopology(F, site) W) :
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, IsAffine (AsSmall.down.obj (X i)).base.left ∧ T (f i) := by
  classical
  have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense
      site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsCoverDense site.siteTopology)
  have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFaithful
      site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFaithful site.siteTopology)
  have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFull
      site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFull site.siteTopology)
  -- covering in the flat site = covering in fppf after forgetting to schemes
  have key : ∀ R : Sieve W, R ∈ FlatTopology(F, site) W ↔
      R.functorPushforward ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.forget S) ∈ Scheme.fppfTopology (AsSmall.down.obj W).base.left := by
    intro R
    rw [CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense
      (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ Pseudofunctor.CoGrothendieck F)
      site.siteTopology R, site.siteTopology_eq, cotangentForget_mem_inducedTopology_iff,
      Sieve.functorPushforward_comp, Sieve.functorPushforward_comp]
    exact Iff.rfl
  obtain ⟨J, A, q, hq, hqs, hqT⟩ := dualPicardFppfFamily ((key T).mp hT)
  have hfac : ∀ j : J, ∃ (Z : AsSmall.{1} F.CoGrothendieck) (g : Z ⟶ W)
      (h : A j ⟶ (AsSmall.down.obj Z).base.left), T g ∧
        q j = h ≫ (AsSmall.down.map g).base.left := by
    intro j
    obtain ⟨Z, g, h, hg, e⟩ := hqT j
    exact ⟨Z, g, h, hg, e⟩
  choose Z g h hg e using hfac
  let Idx := Σ j : J, (Scheme.affineCover (A j)).I₀
  let a : ∀ i : Idx, (Scheme.affineCover (A i.1)).X i.2 ⟶ (AsSmall.down.obj (Z i.1)).base.left :=
    fun i => (Scheme.affineCover (A i.1)).f i.2 ≫ h i.1
  let b : ∀ i : Idx, Over.mk (a i ≫ (AsSmall.down.obj (Z i.1)).base.hom) ⟶
      (AsSmall.down.obj (Z i.1)).base := fun i => Over.homMk (a i) rfl
  let X : Idx → AsSmall.{1} F.CoGrothendieck := fun i => AsSmall.up.obj
    (Pseudofunctor.CoGrothendieck.domainCartesianLift (AsSmall.down.obj (Z i.1)).fiber (b i))
  let p : ∀ i : Idx, X i ⟶ Z i.1 := fun i => AsSmall.up.map
    (Pseudofunctor.CoGrothendieck.cartesianLift (AsSmall.down.obj (Z i.1)).fiber (b i))
  let γ : ∀ i : Idx, (Scheme.affineCover (A i.1)).X i.2 ⟶ (AsSmall.down.obj W).base.left :=
    fun i => (Scheme.affineCover (A i.1)).f i.2 ≫ q i.1
  have hγ : ∀ i, ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.forget S).map (p i ≫ g i.1) = γ i := by
    intro i
    rw [Functor.map_comp]
    change a i ≫ (AsSmall.down.map (g i.1)).base.left = _
    simp only [a, γ, Category.assoc, e]
  have hfppf : Sieve.ofArrows (fun i : Idx => (Scheme.affineCover (A i.1)).X i.2) γ ∈
      Scheme.fppfTopology (AsSmall.down.obj W).base.left := by
    let 𝒱 : (AsSmall.down.obj W).base.left.Cover Scheme.fppfPrecoverage :=
      Scheme.Cover.mkOfCovers _ _ γ (fun x => by
        obtain ⟨j, y, hy⟩ := hqs x
        obtain ⟨k, z, hz⟩ := (Scheme.affineCover (A j)).exists_eq y
        refine ⟨⟨j, k⟩, z, ?_⟩
        simp only [γ, Scheme.Hom.comp_apply, hz, hy]) (fun i => by
          obtain ⟨h1, h2⟩ := hq i.1
          have : Flat (q i.1) := h1
          have : LocallyOfFinitePresentation (q i.1) := h2
          exact ⟨inferInstanceAs (Flat ((Scheme.affineCover (A i.1)).f i.2 ≫ q i.1)),
            inferInstanceAs (LocallyOfFinitePresentation
              ((Scheme.affineCover (A i.1)).f i.2 ≫ q i.1))⟩)
    exact Precoverage.generate_mem_toGrothendieck 𝒱.mem₀
  refine ⟨Idx, X, fun i => p i ≫ g i.1, ?_, fun i => ⟨?_, T.downward_closed (hg i.1) (p i)⟩⟩
  · rw [key, Sieve.functorPushforward_ofArrows]
    refine Scheme.fppfTopology.superset_covering ?_ hfppf
    rintro B _ ⟨_, u, _, ⟨i⟩, rfl⟩
    refine Sieve.downward_closed _ ?_ u
    exact ⟨_, 𝟙 _, _, Presieve.ofArrows.mk i, (Category.id_comp _).trans (hγ i)⟩
  · change IsAffine (AlgebraicGeometry.Spec _)
    infer_instance

/-- On a big-flat piece carrying a section of the inverse image of a chart
representable and a local presentation of `E` on that chart, there is a covering
family, indexed in universe `0`, by objects with affine underlying scheme, such
that on the slice over each member the slice restriction of the derived dual
along the ringed-topos morphism is represented by a two-term complex whose
terms are realizations of quasi-coherent sheaves on the underlying scheme of
that member. -/
private theorem dualPicardSliceDualOfSection
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (V : Scheme.{0})
    (v₀ : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀)
    (hpres : HasLocalPresentation hDM E v₀)
    (hpHat : Nonempty ((presheafToSheaf FlatTopology(F, site) (Type 1)).obj (yoneda.obj Y) ⟶
      v.geometric.L.obj ((presheafToSheaf (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V,
          (v₀ : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V)).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
          hv₀⟩)))) :
    ∃ (J : Type) (X : J → AsSmall.{1} F.CoGrothendieck) (f : ∀ j, X j ⟶ Y),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) Y ∧
      ∀ j, IsAffine (AsSmall.down.obj (X j)).base.left ∧
        letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over (X j))
        letI : HasDerivedCategory.{1}
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X j))) :=
          MorphismProperty.hasLocalizationOfLocallySmall
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
        letI : PreservesFiniteLimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X j)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X j)).1.1
        letI : PreservesFiniteColimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X j)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X j)).1.2
        letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X j)).Additive :=
          { map_add := by intros; rfl }
        ∃ (C : CochainComplex
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X j))) ℤ),
          (∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n)) ∧
          (∀ n : ℤ, n = 0 ∨ n = 1 →
            ∃ M : QuasicoherentSheaf (AsSmall.down.obj (X j)).base.left,
              Nonempty (C.X n ≅
                ((flatSlice_vectorModuleRealizationBundle F site (X j)).functor).obj M)) ∧
          Nonempty ((SheafOfModules.overFunctor
              (ringCatSheaf (FlatRing(site))) (X j)).mapDerivedCategory.obj
              ((DmStackDualComplex F hF hStk site hDM v
                (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
            (DerivedCategory.Q
              (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X j)))).obj C) := by
  classical
  letI hder : ∀ Z : AsSmall.{1} F.CoGrothendieck, HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Z)) :=
    fun Z => by
      letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Z)
      exact MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
  letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
    { map_add := by intros; rfl }
  have hpres0 := hpres
  obtain ⟨hVi, instVi, P, hPz, hPf, ⟨ιP⟩⟩ := hpres
  letI := instVi
  let U : AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V,
      (v₀ : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V)).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
      hv₀⟩
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk).over U))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (EtaleRing(F, hF, hStk).over U))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site).over Y))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (FlatRing(site).over Y))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  obtain ⟨pHat⟩ := hpHat
  obtain ⟨rEt, rFl, ψ, square, eFl, hStructFl, ⟨hModEt⟩, ⟨hModFl⟩⟩ :
      ∃ (rEt : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) (EtaleRing(F, hF, hStk).over U))
        (rFl : Sheaf.RingedToposMorphism FlatRing(site) (FlatRing(site).over Y))
        (ψ : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y))
        (square : Sheaf.RingedToposMorphism.Iso
          (Sheaf.RingedToposMorphism.comp rEt ψ) (Sheaf.RingedToposMorphism.comp v rFl))
        (eFl : rFl.geometric.L ≅ FlatTopology(F, site).overPullback (Type 1) Y)
        (hStructFl :
          (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            rFl.geometric).hom.app FlatRing(site) ≫
            (sheafCompose (FlatTopology(F, site).over Y) (forget CommRingCat.{1})).map
              rFl.structureMap =
          eFl.hom.app ((sheafCompose FlatTopology(F, site)
            (forget CommRingCat.{1})).obj FlatRing(site))),
        Nonempty (Sheaf.modulePullback EtaleRing(F, hF, hStk) (EtaleRing(F, hF, hStk).over U) rEt ≅
          SheafOfModules.overFunctor (ringCatSheaf EtaleRing(F, hF, hStk)) U) ∧
        Nonempty (Sheaf.modulePullback FlatRing(site) (FlatRing(site).over Y) rFl ≅
          SheafOfModules.overFunctor (ringCatSheaf FlatRing(site)) Y) := by
    exact dualPicardChartSliceSquareAux U Y _ _ v pHat
  have hpresU : ∃ (P_U : CochainComplex (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk).over U))) ℤ),
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P_U.X n)) ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing(F, hF, hStk).over U)) (P_U.X n)) ∧
      Nonempty ((Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) (EtaleRing(F, hF, hStk).over U) rEt).obj E ≅
        (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk).over U)))).obj P_U) := by
    exact slicePresentation_of_localPresentation hDM E V v₀ hv₀ hpres0 U rfl rEt hModEt
  obtain ⟨P_U, hP_Uz, hP_Uf, ⟨ιU⟩⟩ := hpresU
  have hP_Uprop : (∀ i : ℤ, i < -1 ∨ 0 < i → IsZero (P_U.X i)) ∧
      ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing(F, hF, hStk).over U)) (P_U.X i) :=
    ⟨fun i hi => hP_Uz i (by omega) (by omega), fun i h1 h2 => hP_Uf i (by omega)⟩
  obtain ⟨ePull⟩ := finiteLocallyFree_pullbackDerivedDual (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ (-1) 0
  obtain ⟨eSlice, _heSlice⟩ := derivedDual_sliceComparison U Y EtaleRing(F, hF, hStk) FlatRing(site) v rEt rFl ψ square
    ⟨hModEt⟩ ⟨hModFl⟩ eFl hStructFl
  obtain ⟨b₀fl, _hb₀fl, _mFl, aFl, _haFl, _hagreeFl⟩ :=
    derivedSliceTotalLeftPullback_monoidalIso Y FlatRing(site) rFl eFl hStructFl
  have hconv : Nonempty ((DmStackDualComplex F hF hStk site hDM v
        (derivedSheafMonoidalClosedData FlatRing(site))).obj (op E) ≅
      letI := derived_monoidal_structure FlatRing(site)
      letI := (derivedSheafMonoidalClosed FlatRing(site)).some
      (((Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op E))) := by
    refine ⟨?_⟩
    letI := derived_monoidal_structure FlatRing(site)
    let P := (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
      FlatRing(site) v).obj E
    let adjData := letI := derivedSheafMonoidalClosedData (FlatRing(site))
      ihom.adjunction P
    let adjSome := letI := (derivedSheafMonoidalClosed (FlatRing(site))).some
      ihom.adjunction P
    exact (adjData.rightAdjointUniq adjSome).app (𝟙_ _)
  letI : (Sheaf.modulePullback (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ).choose
  let P' : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site).over Y))) ℤ :=
    ((Sheaf.modulePullback (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P_U
  have hP'z : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i) := by
    intro i hi1 hi0
    change IsZero ((Sheaf.modulePullback (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ).obj (P_U.X i))
    exact Functor.map_isZero _ (hP_Uz i hi1 hi0)
  let C₀ : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site).over Y))) ℤ :=
    (sheafCochainDual (FlatRing(site).over Y)).obj (op P')
  let C : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site).over Y))) ℤ :=
    HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
      ((MonoidalClosed.pre (P'.d (-1) 0)).app
        (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y)))) (by decide)
  obtain ⟨eTwo⟩ := sheafCochainDual_twoTerm (FlatRing(site).over Y) P' hP'z
  have hzero : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n) := by
    intro n h0 h1
    exact HomologicalComplex.isZero_double_X _ (by decide) n h0 h1
  haveI : HasPullbacks F.CoGrothendieck := by
    refine @hasPullbacks_of_hasLimit_cospan F.CoGrothendieck _ ?_
    intro A B Cc f g
    let p := Pseudofunctor.CoGrothendieck.forget F
    have : p.IsStronglyCartesian (p.map f) f :=
      Functor.IsFiberedInGroupoids.isStronglyCartesian
        (p := Pseudofunctor.CoGrothendieck.forget F) _ f
    exact Stacks.CategoryTheory.Functor.IsFibered.hasPullback_of_isStronglyCartesian p f g
  haveI : HasPullbacks (AsSmall.{1} F.CoGrothendieck) := inferInstance
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) :=
    Stack.etaleSite_hasPullbacks _
  have hP'fl : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (FlatRing(site).over Y)) (P'.X n) := by
    intro n hn
    change SheafOfModules.isFiniteLocallyFree _
      ((Sheaf.modulePullback (EtaleRing(F, hF, hStk).over U) (FlatRing(site).over Y) ψ).obj
        (P_U.X n))
    exact HodgeAtoms.Stack.modulePullback_isFiniteLocallyFree ψ (P_U.X n) (hP_Uf n hn)
  have hflf0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y)) (C.X 0) := by
    haveI : (P'.X 0).IsLocallyFree := (hP'fl 0 (Or.inr rfl)).1
    haveI : SheafOfModules.isFinitePresentation (ringCatSheaf (FlatRing(site).over Y))
      (P'.X 0) := (hP'fl 0 (Or.inr rfl)).2
    have hdual0 : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (FlatRing(site).over Y))
        ((MonoidalClosed.internalHom.obj (op (P'.X 0))).obj
          (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y)))) :=
      SheafOfModules.isFiniteLocallyFree_ihom_unit (P'.X 0)
    have e0 : C.X 0 ≅ (MonoidalClosed.internalHom.obj (op (P'.X 0))).obj
        (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y))) :=
      HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ))
        ((MonoidalClosed.pre (P'.d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y)))) (by decide)
    exact (SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y))).prop_of_iso e0.symm hdual0
  have hflf1 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y)) (C.X 1) := by
    haveI : (P'.X (-1)).IsLocallyFree := (hP'fl (-1) (Or.inl rfl)).1
    haveI : SheafOfModules.isFinitePresentation (ringCatSheaf (FlatRing(site).over Y))
      (P'.X (-1)) := (hP'fl (-1) (Or.inl rfl)).2
    have hdual1 : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (FlatRing(site).over Y))
        ((MonoidalClosed.internalHom.obj (op (P'.X (-1)))).obj
          (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y)))) :=
      SheafOfModules.isFiniteLocallyFree_ihom_unit (P'.X (-1))
    have e1 : C.X 1 ≅ (MonoidalClosed.internalHom.obj (op (P'.X (-1)))).obj
        (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y))) :=
      HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := (0 : ℤ)) (i₁ := (1 : ℤ))
        ((MonoidalClosed.pre (P'.d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf (FlatRing(site).over Y)))) (by decide) (by decide)
    exact (SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y))).prop_of_iso e1.symm hdual1
  have hiso : Nonempty ((SheafOfModules.overFunctor (ringCatSheaf FlatRing(site)) Y).mapDerivedCategory.obj
      ((DmStackDualComplex F hF hStk site hDM v
        (derivedSheafMonoidalClosedData FlatRing(site))).obj (op E)) ≅
      (DerivedCategory.Q (C := SheafOfModules.{1}
        ((ringCatSheaf FlatRing(site)).over Y))).obj C) := by
    refine ⟨?_⟩
    letI := derived_monoidal_structure FlatRing(site)
    letI := (derivedSheafMonoidalClosed FlatRing(site)).some
    letI := derived_monoidal_structure (FlatRing(site).over Y)
    letI := (derivedSheafMonoidalClosed (FlatRing(site).over Y)).some
    exact ((SheafOfModules.overFunctor (ringCatSheaf FlatRing(site)) Y).mapDerivedCategory.mapIso
        hconv.some) ≪≫
      (aFl.symm.app _) ≪≫
      (eSlice.app (op E)) ≪≫
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf (FlatRing(site).over Y)))))).mapIso
          (((Sheaf.ringedToposTotalLeftPullback (EtaleRing(F, hF, hStk).over U)
            (FlatRing(site).over Y) ψ).mapIso
            ιU).symm.op)) ≪≫
      (ePull.app (op ⟨P_U, hP_Uprop⟩)) ≪≫
      ((DerivedCategory.Q (C := SheafOfModules.{1}
        (ringCatSheaf (FlatRing(site).over Y)))).mapIso eTwo)
  let CB : CochainComplex (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ := C
  have hisoB : Nonempty ((SheafOfModules.overFunctor
        (ringCatSheaf (FlatRing(site))) Y).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      (DerivedCategory.Q
        (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))).obj CB) := hiso
  have hflf0B : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y)) (CB.X 0) := hflf0
  have hflf1B : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (FlatRing(site).over Y)) (CB.X 1) := hflf1
  have hzB : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (CB.X n) := hzero
  haveI : ∀ Z : AsSmall.{1} F.CoGrothendieck, PreservesFiniteLimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Z) :=
    fun Z => (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Z).1.1
  haveI : ∀ Z : AsSmall.{1} F.CoGrothendieck, PreservesFiniteColimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Z) :=
    fun Z => (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Z).1.2
  haveI : ∀ Z : AsSmall.{1} F.CoGrothendieck,
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Z).Additive :=
    fun Z => { map_add := by intros; rfl }
  obtain ⟨T, hT, hT2⟩ := twoTerm_free_refinement (J := FlatTopology(F, site))
    (R := FlatRing(site)) Y
    ((DmStackDualComplex F hF hStk site hDM v
      (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))
    CB hzB hflf0B hflf1B hisoB.some
  obtain ⟨J, X, f, hfcov, hfX⟩ := dualPicardAffineRefinement F hF site Y T hT
  refine ⟨J, X, f, hfcov, fun j => ⟨(hfX j).1, ?_⟩⟩
  obtain ⟨L, hzL, hfreeL, hisoL⟩ := hT2 (X j) (f j) (hfX j).2
  refine ⟨L, hzL, ?_, hisoL⟩
  intro n hn
  obtain ⟨k, ⟨eL⟩⟩ := hfreeL n hn
  obtain ⟨eG⟩ := HodgeAtoms.Stack.chartSlice_free_iso F site (U := X j) k
  have e1 : SheafOfModules.free (R := ringCatSheaf (FlatRing(site).over (X j)))
        (ULift.{1} (Fin k)) ≅
      ⨁ fun _ : ULift.{1} (Fin k) =>
        SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j))) :=
    IsColimit.coconePointUniqueUpToIso
      (SheafOfModules.isColimitFreeCofan (ULift.{1} (Fin k))) (biproduct.isColimit _)
  haveI hFin : HasBiproduct (fun _ : Fin k =>
      SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j)))) := inferInstance
  haveI hULift : HasBiproduct (fun _ : ULift.{1} (Fin k) =>
      SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j)))) := inferInstance
  have e2 : (⨁ fun _ : ULift.{1} (Fin k) =>
        SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j)))) ≅
      ⨁ fun _ : Fin k =>
        SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j))) :=
    { hom := biproduct.desc (fun a => biproduct.ι
          (fun _ : Fin k => SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j))))
          a.down)
      inv := biproduct.desc (fun b => biproduct.ι
          (fun _ : ULift.{1} (Fin k) =>
            SheafOfModules.unit (ringCatSheaf (FlatRing(site).over (X j)))) (ULift.up b))
      hom_inv_id := by
        apply biproduct.hom_ext'
        rintro ⟨a⟩
        simp [biproduct.ι_desc]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro b
        simp [biproduct.ι_desc] }
  haveI hFinB : HasBiproduct (fun _ : Fin k =>
      SheafOfModules.unit ((ringCatSheaf (FlatRing(site))).over (X j))) := inferInstance
  have e12 : L.X n ≅ ⨁ fun _ : Fin k =>
      SheafOfModules.unit ((ringCatSheaf (FlatRing(site))).over (X j)) :=
    eL ≪≫ e1 ≪≫ e2
  exact ⟨(FiniteLocallyFreeSheaf.toQuasicoherent _).obj
    (FiniteLocallyFreeSheaf.free _ (Fin k)), ⟨e12 ≪≫ eG.symm⟩⟩


/-- The test object `W` has a covering family, indexed in universe `0`, by affine
big-flat pieces each carrying a section of the inverse image of a presenting
chart representable, for a chart carrying a local presentation of `E`. -/
private theorem dualPicardCoverOfSections
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (W : AsSmall.{1} F.CoGrothendieck) :
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, IsAffine (AsSmall.down.obj (X i)).base.left ∧
        ∃ (V : Scheme.{0}) (v₀ : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
          (hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀),
          HasLocalPresentation hDM E v₀ ∧
          Nonempty ((presheafToSheaf FlatTopology(F, site) (Type 1)).obj (yoneda.obj (X i)) ⟶
            v.geometric.L.obj ((presheafToSheaf (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Type 1)).obj
              (yoneda.obj ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V,
                (v₀ : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V)).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
                hv₀⟩))) := by
  classical
  obtain ⟨ι, V, v₀, hv₀, hsurj, hpres⟩ := hE
  have hcov := jointEtaleCharts_coversTop hDM V v₀ hv₀ hsurj
  let U : ULift.{1} ι → AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor :=
    fun i => ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (V i.down), v₀ i.down, hv₀ i.down⟩
  have hU : (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).CoversTop U := by
    intro Q
    refine GrothendieckTopology.superset_covering _ ?_ (hcov Q)
    rintro Z q ⟨i, ⟨t⟩⟩
    exact ⟨⟨i⟩, ⟨t⟩⟩
  obtain ⟨I', Y, idx, s, hY⟩ := moduleInverseImageLocalChartCover v.geometric U hU
  obtain ⟨I, X, f, hf, hX⟩ := dualPicardAffineRefinement F hF site W _ (hY W)
  refine ⟨I, X, f, hf, fun i => ⟨(hX i).1, ?_⟩⟩
  obtain ⟨j, ⟨t⟩⟩ := (hX i).2
  refine ⟨V (idx j).down, v₀ (idx j).down, hv₀ (idx j).down, hpres (idx j).down, ⟨?_⟩⟩
  exact ((sheafificationAdjunction FlatTopology(F, site) (Type 1)).homEquiv _ _).symm
    (yonedaEquiv.symm ((v.geometric.L.obj ((presheafToSheaf _ (Type 1)).obj
      (yoneda.obj (U (idx j))))).obj.map t.op (s j)))

/-- Let `E` have perfect amplitude in `[-1, 0]` and let `W` be a test object of
the big flat site. There is a covering family of `W`, indexed in universe `0`,
by objects with affine underlying scheme, such that on the slice over each
member the derived dual of `E` along an arbitrary ringed-topos morphism is
isomorphic to a two-term complex in degrees `0` and `1` whose terms are
realizations of quasi-coherent sheaves on the underlying scheme. -/
@[blueprint "dual_picard_local_classes_compare"]
theorem dualPicardLocalClasses_compare
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (W : AsSmall.{1} F.CoGrothendieck) :
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, IsAffine (AsSmall.down.obj (X i)).base.left ∧
        letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over (X i))
        letI : HasDerivedCategory.{1}
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X i))) :=
          MorphismProperty.hasLocalizationOfLocallySmall
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
        letI : PreservesFiniteLimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X i)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X i)).1.1
        letI : PreservesFiniteColimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X i)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X i)).1.2
        letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X i)).Additive :=
          { map_add := by intros; rfl }
        ∃ (C : CochainComplex
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X i))) ℤ),
          (∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n)) ∧
          (∀ n : ℤ, n = 0 ∨ n = 1 →
            ∃ M : QuasicoherentSheaf (AsSmall.down.obj (X i)).base.left,
              Nonempty (C.X n ≅
                ((flatSlice_vectorModuleRealizationBundle F site (X i)).functor).obj M)) ∧
          Nonempty ((SheafOfModules.overFunctor
              (ringCatSheaf (FlatRing(site))) (X i)).mapDerivedCategory.obj
              ((DmStackDualComplex F hF hStk site hDM v
                (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
            (DerivedCategory.Q
              (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X i)))).obj C) := by
  obtain ⟨I, X, f, hcov, hpiece⟩ :=
    dualPicardCoverOfSections F hF hStk site hDM v E hE W
  have key : ∀ i, ∃ (J : Type) (X' : J → AsSmall.{1} F.CoGrothendieck)
      (f' : ∀ j, X' j ⟶ X i),
      Sieve.ofArrows X' f' ∈ FlatTopology(F, site) (X i) ∧
      ∀ j, IsAffine (AsSmall.down.obj (X' j)).base.left ∧
        letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over (X' j))
        letI : HasDerivedCategory.{1}
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X' j))) :=
          MorphismProperty.hasLocalizationOfLocallySmall
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
        letI : PreservesFiniteLimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X' j)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X' j)).1.1
        letI : PreservesFiniteColimits
            (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X' j)) :=
          (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) (X' j)).1.2
        letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) (X' j)).Additive :=
          { map_add := by intros; rfl }
        ∃ (C : CochainComplex
            (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X' j))) ℤ),
          (∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n)) ∧
          (∀ n : ℤ, n = 0 ∨ n = 1 →
            ∃ M : QuasicoherentSheaf (AsSmall.down.obj (X' j)).base.left,
              Nonempty (C.X n ≅
                ((flatSlice_vectorModuleRealizationBundle F site (X' j)).functor).obj M)) ∧
          Nonempty ((SheafOfModules.overFunctor
              (ringCatSheaf (FlatRing(site))) (X' j)).mapDerivedCategory.obj
              ((DmStackDualComplex F hF hStk site hDM v
                (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
            (DerivedCategory.Q
              (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over (X' j)))).obj C) := by
    intro i
    obtain ⟨haff, V, v₀, hv₀, hpres, hpHat⟩ := hpiece i
    exact dualPicardSliceDualOfSection F hF hStk site hDM v E (X i) V v₀ hv₀ hpres hpHat
  choose J X' f' hcov' hpiece' using key
  have hR : ∀ i, Sieve.generate (Presieve.ofArrows (X' i) (f' i)) ∈
      FlatTopology(F, site) (X i) := fun i => hcov' i
  have hbind := (FlatTopology(F, site)).bindOfArrows hcov hR
  have hcovTot : Sieve.ofArrows (fun ij : Σ i, J i => X' ij.1 ij.2)
      (fun ij => f' ij.1 ij.2 ≫ f ij.1) ∈ FlatTopology(F, site) W := by
    refine (FlatTopology(F, site)).superset_covering ?_ hbind
    intro Z g hg
    obtain ⟨A, u, g0, hg0, rfl⟩ := hg
    cases hg0 with
    | mk i g hg =>
      cases hg with
      | mk j =>
        rw [Sieve.mem_ofArrows_iff]
        exact ⟨⟨i, j⟩, u, rfl⟩
  exact ⟨Σ i, J i, fun ij => X' ij.1 ij.2, fun ij => f' ij.1 ij.2 ≫ f ij.1,
    hcovTot, fun ij => hpiece' ij.1 ij.2⟩

end HodgeAtoms
