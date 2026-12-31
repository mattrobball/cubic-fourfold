module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_chart_cover_etale_of_atlas_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_coarse_common_open
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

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

/-- The stack morphism classified by a point of the big flat site: the object of the
slice extension over the underlying scheme classified by `(U, x)`. -/
noncomputable def dualPicardPtHom {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (Y : AsSmall.{1} F.CoGrothendieck) :
    StackInGroupoids.Hom (schemeStack (AsSmall.down.obj Y).base.left)
      (StackOver.ofSlice F hF hStk).X :=
  (StackInGroupoids.yonedaEquiv _ _).inverse.obj
    (⟨AsSmall.down.obj Y, rfl⟩ :
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj
        ⟨op (AsSmall.down.obj Y).base.left⟩))

/-- Restriction of a local presentation along an arbitrary morphism of scheme charts
(the étale-representability hypothesis on the target chart in
`local_presentation_restriction` is not used there). -/
private theorem dualPicardRestrictPresentation
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hV : IsDeligneMumford (schemeStack V))
    [HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))]
    (P : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) ℤ)
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (P.X n))
    (ι : DerivedCategory.Q.obj P ≅ (dmStackDerivedPullback v hX hV).obj E)
    {V' : Scheme.{0}} (v' : StackInGroupoids.Hom (schemeStack V') X)
    (hV' : IsDeligneMumford (schemeStack V'))
    [HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor)))]
    (φ : V' ⟶ V)
    (α : @Iso ((schemeStack V').toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      v' ((schemeStackMap φ).vcomp v)) :
    let cα := Iso.app
      (dmEtaleDerivedTwoMorphism hX hV' α ≪≫
        dmDerivedPullbackCompIso v (schemeStackMap φ) hX hV hV') E
    let cP := (Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).app P
    (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X n)) ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
          ((((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X n)) ∧
      Nonempty { comparison : DerivedCategory.Q.obj (((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) ≅
          (dmStackDerivedPullback v' hX hV').obj E //
        cP ≫ comparison.hom =
          ((dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm).hom } := by
  intro cα cP
  refine ⟨?_, ?_, ?_⟩
  · intro n hn₁ hn₀
    have hZ : IsZero (P.X n) := hPz n hn₁ hn₀
    have hobj : (((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).X n =
        (CategoryTheory.Sheaf.modulePullback
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).obj (P.X n) := rfl
    rw [hobj]
    exact CategoryTheory.Functor.map_isZero _ hZ
  · intro n hn
    exact localPresentation_restriction_pullback_isFiniteLocallyFree hV hV' (schemeStackMap φ)
      (P.X n) (hPf n hn)
  · have : IsIso cP := by
      exact localPresentation_restriction_cochain_comparison_iso
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV') P hPz hPf
    refine ⟨(asIso cP).symm ≪≫
      (dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm, ?_⟩
    change (asIso cP).hom ≫ (asIso cP).inv ≫
      ((dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm).hom = _
    exact (asIso cP).hom_inv_id_assoc _

/-- The test object `W` of the big flat site has a covering family, indexed in
universe `0`, by affine pieces over each of which `E` has a local presentation
along a chart factoring through a scheme chart of the slice stack. -/
@[blueprint "dual_picard_local_classes_cover"]
theorem dualPicardLocalClasses_cover
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (W : AsSmall.{1} F.CoGrothendieck) :
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, IsAffine (AsSmall.down.obj (X i)).base.left ∧
        ∃ (V : Scheme.{0}) (φ : (AsSmall.down.obj (X i)).base.left ⟶ V)
          (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X),
          IsRepresentableWith (HoldsViaSome @Etale) v ∧
          Nonempty (@Iso ((schemeStack (AsSmall.down.obj (X i)).base.left).toSchPseudofunctor ⟶
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
            (dualPicardPtHom F hF hStk (X i)) ((schemeStackMap φ).vcomp v)) ∧
          HasLocalPresentation hDM E ((schemeStackMap φ).vcomp v) := by
  classical
  let U := (AsSmall.down.obj W).base
  let x := (AsSmall.down.obj W).fiber
  let ptW := dualPicardPtHom F hF hStk W
  obtain ⟨ι, V, v, hv, hsurj, hpres⟩ := hE
  have hRchoice : ∀ i, ∃ R : SpaceRep (v i) ptW, HoldsViaSome @Etale R.toBase :=
    fun i => (hv i).2.2 U.left ptW
  choose R hR using hRchoice
  have hAchoice : ∀ i, ∃ (Wsc : Scheme.{0}) (a : yoneda.obj Wsc ⟶ (R i).space),
      EtaleAtlas a :=
    fun i => (R i).isAlgebraicSpace.exists_etaleAtlas
  choose Wsc a ha using hAchoice
  let γ : ∀ i, Wsc i ⟶ U.left := fun i => yoneda.preimage (a i ≫ (R i).toBase)
  let φ : ∀ i, Wsc i ⟶ V i := fun i => yoneda.preimage (a i ≫ (R i).toSource)
  have hγmap : ∀ i, yoneda.map (γ i) = a i ≫ (R i).toBase :=
    fun i => yoneda.map_preimage _
  have hγet : ∀ i, Etale (γ i) := by
    intro i
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists ((R i).toBase)).mp (hR i)
    exact etale_preimage_atlas_comp (ha i) π.isEtaleAtlas (R i).toBase hπ
  have hpresOf : ∀ (i : ι) {T : Scheme.{0}} (ψ : T ⟶ V i)
      {w : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X}
      (hT : IsDeligneMumford (schemeStack T))
      [HasDerivedCategory.{1} (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))]
      (α : @Iso ((schemeStack T).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) _
        w ((schemeStackMap ψ).vcomp (v i))),
      HasLocalPresentation hDM E w := by
    intro i T ψ w hT instT α
    obtain ⟨hVi, instVi, P, hPz, hPf, ⟨ι0⟩⟩ := hpres i
    letI := instVi
    letI := instT
    have ι' : DerivedCategory.Q.obj P ≅
        (dmStackDerivedPullback (v i) hDM hVi).obj E := ι0.symm
    obtain ⟨hz, hf, ⟨⟨compIso, -⟩⟩⟩ :=
      dualPicardRestrictPresentation hDM E (v i) (hv i) hVi P hPz hPf ι' w hT ψ α
    exact ⟨hT, inferInstance, _, hz, hf, ⟨compIso.symm⟩⟩
  have hsurjγ : ∀ (T : Scheme.{0}) (ψ : T ⟶ U.left) (x : T),
      ∃ (j : ι) (w0 : Wsc j), γ j w0 = ψ x := by
    intro T ψ x
    obtain ⟨i, RT, yT, hyT⟩ := hsurj T ((schemeStackMap ψ).vcomp ptW) x
    obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap (v i) ptW (R i) ψ
    obtain ⟨yC, hyC⟩ := spaceRep_point_transport RT Rc yT
    set p : Points (pullback (R i).toBase (yoneda.map ψ)) :=
      Points.map eRc.hom yC with hp
    have hp2 : Points.map (pullback.snd (R i).toBase (yoneda.map ψ)) p =
        schemePoint T x := by
      rw [hp, ← pointsMap_comp, heRc, hyC, hyT]
    obtain ⟨w0, hw0⟩ := etaleAtlas_points_surjective (a i) (ha i)
      (Points.map (pullback.fst (R i).toBase (yoneda.map ψ)) p)
    have hw0' : Points.map (a i) (schemePoint (Wsc i) w0) =
        Points.map (pullback.fst (R i).toBase (yoneda.map ψ)) p := hw0
    have hγψ : γ i w0 = ψ x := by
      apply schemePoint_injective U.left
      rw [← schemePoint_map (γ i) w0, ← schemePoint_map ψ x, hγmap i, pointsMap_comp,
        hw0', ← pointsMap_comp, pullback.condition, pointsMap_comp, hp2]
    exact ⟨i, w0, hγψ⟩
  -- The affine pieces: an affine open cover of each `Wsc i`, pulled back to `W`.
  let Idx := Σ i : ι, (Scheme.affineCover (Wsc i)).I₀
  let γ' : ∀ i : Idx, (Scheme.affineCover (Wsc i.1)).X i.2 ⟶ U.left :=
    fun i => (Scheme.affineCover (Wsc i.1)).f i.2 ≫ γ i.1
  let base' : Idx → Over S := fun i => Over.mk (γ' i ≫ U.hom)
  let homγ' : ∀ i : Idx, base' i ⟶ U := fun i => Over.homMk (γ' i) (by
    show γ' i ≫ U.hom = γ' i ≫ U.hom
    rfl)
  let pieceObj : Idx → F.CoGrothendieck :=
    fun i => Pseudofunctor.CoGrothendieck.domainCartesianLift x (homγ' i)
  let Xfam : Idx → AsSmall.{1} F.CoGrothendieck := fun i => AsSmall.up.obj (pieceObj i)
  let ffam : ∀ i : Idx, Xfam i ⟶ W :=
    fun i => AsSmall.up.map (Pseudofunctor.CoGrothendieck.cartesianLift x (homγ' i))
  have hγ'et : ∀ i : Idx, Etale (γ' i) := by
    intro i
    haveI : Etale (γ i.1) := hγet i.1
    haveI : Etale ((Scheme.affineCover (Wsc i.1)).f i.2) := inferInstance
    show Etale ((Scheme.affineCover (Wsc i.1)).f i.2 ≫ γ i.1)
    infer_instance
  have hsurjPoints : ∀ p : U.left,
      ∃ i : Idx, ∃ q : (Scheme.affineCover (Wsc i.1)).X i.2, γ' i q = p := by
    intro p
    obtain ⟨j, w0, hw0⟩ := hsurjγ U.left (𝟙 U.left) p
    obtain ⟨i2, q, hq⟩ := (Scheme.affineCover (Wsc j)).exists_eq w0
    refine ⟨⟨j, i2⟩, q, ?_⟩
    calc γ' ⟨j, i2⟩ q = γ j ((Scheme.affineCover (Wsc j)).f i2 q) := rfl
      _ = γ j w0 := congrArg _ hq
      _ = p := hw0
  have hfppf : Sieve.ofArrows (fun i : Idx => (Scheme.affineCover (Wsc i.1)).X i.2) γ' ∈
      Scheme.fppfTopology U.left := by
    let 𝒰 : U.left.Cover Scheme.fppfPrecoverage :=
      Scheme.Cover.mkOfCovers _ _ γ' hsurjPoints (fun i => by
        haveI : Etale (γ' i) := hγ'et i
        exact ⟨inferInstance, inferInstance⟩)
    exact Precoverage.generate_mem_toGrothendieck 𝒰.mem₀
  have hcover : Sieve.ofArrows Xfam ffam ∈ FlatTopology(F, site) W := by
    have h1 : (Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down ∈
        site.siteTopology (AsSmall.down.obj W) := by
      rw [site.siteTopology_eq, cotangentForget_mem_inducedTopology_iff]
      show Sieve.overEquiv (AsSmall.down.obj W).base
          (((Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down).functorPushforward
            (Pseudofunctor.CoGrothendieck.forget F)) ∈
        Scheme.fppfTopology (AsSmall.down.obj W).base.left
      show (((Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down).functorPushforward
          (Pseudofunctor.CoGrothendieck.forget F)).functorPushforward (Over.forget S) ∈
        Scheme.fppfTopology (AsSmall.down.obj W).base.left
      rw [← Sieve.functorPushforward_comp, ← Sieve.functorPushforward_comp,
        Sieve.functorPushforward_ofArrows]
      exact hfppf
    haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsCoverDense site.siteTopology)
    haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFaithful
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFaithful site.siteTopology)
    haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFull
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFull site.siteTopology)
    exact (CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense
      (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ Pseudofunctor.CoGrothendieck F)
      site.siteTopology (Sieve.ofArrows Xfam ffam)).mpr h1
  refine ⟨Idx, Xfam, ffam, hcover, ?_⟩
  intro i
  obtain ⟨hVi, instVi, P, hPz, hPf, ⟨ι0⟩⟩ := hpres i.1
  let φ' : (Scheme.affineCover (Wsc i.1)).X i.2 ⟶ V i.1 :=
    (Scheme.affineCover (Wsc i.1)).f i.2 ≫ φ i.1
  have hpres' : HasLocalPresentation hDM E ((schemeStackMap φ').vcomp (v i.1)) := by
    have hWi : IsDeligneMumford (schemeStack (Wsc i.1)) :=
      schemeStack_isDeligneMumford _
    letI : HasDerivedCategory.{1} (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing
          (schemeStack ((Scheme.affineCover (Wsc i.1)).X i.2)).toSchPseudofunctor))) :=
      smallEtaleHasDerivedCategory _
    exact hpresOf i.1 φ' (schemeStack_isDeligneMumford _) (Iso.refl _)
  have hα : Nonempty (@Iso
      ((schemeStack (AsSmall.down.obj (Xfam i)).base.left).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
      (dualPicardPtHom F hF hStk (Xfam i)) ((schemeStackMap φ').vcomp (v i.1))) := by
    obtain ⟨m⟩ := spaceRep_etalePres_mod (v i.1) ptW (R i.1) (a i.1)
    obtain ⟨eα⟩ := isoOfStrongTransModification
      (fun t => (StackOver.ofSlice F hF hStk).X.isGroupoid_obj t) m
    have h1 : Nonempty (@Iso
        ((schemeStack (AsSmall.down.obj (Xfam i)).base.left).toSchPseudofunctor ⟶
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
        (dualPicardPtHom F hF hStk (Xfam i)) ((schemeStackMap (γ' i)).vcomp ptW)) := by
      refine ⟨(StackInGroupoids.yonedaEquiv _ _).functor.preimageIso ?_⟩
      exact ⟨(StackInGroupoids.yonedaEquiv
          (AsSmall.down.obj (Xfam i)).base.left
          (StackOver.ofSlice F hF hStk).X).counitIso.hom.app
          (⟨AsSmall.down.obj (Xfam i), rfl⟩ :
            ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj
              ⟨op (AsSmall.down.obj (Xfam i)).base.left⟩)),
        (StackInGroupoids.yonedaEquiv
          (AsSmall.down.obj (Xfam i)).base.left
          (StackOver.ofSlice F hF hStk).X).counitIso.inv.app
          (⟨AsSmall.down.obj (Xfam i), rfl⟩ :
            ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj
              ⟨op (AsSmall.down.obj (Xfam i)).base.left⟩)),
        by
          exact NatTrans.congr_app (StackInGroupoids.yonedaEquiv _ _).counitIso.hom_inv_id _,
        by
          exact NatTrans.congr_app (StackInGroupoids.yonedaEquiv _ _).counitIso.inv_hom_id _⟩
    obtain ⟨e1⟩ := h1
    have step1 : @Iso ((schemeStack (AsSmall.down.obj (Xfam i)).base.left).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
        ((schemeStackMap (γ' i)).vcomp ptW)
        ((schemeStackMap ((Scheme.affineCover (Wsc i.1)).f i.2)).vcomp
          ((schemeStackMap (γ i.1)).vcomp ptW)) := by
      rw [show γ' i = (Scheme.affineCover (Wsc i.1)).f i.2 ≫ γ i.1 from rfl,
        schemeStackMap_comp_eq]
      exact Pseudofunctor.StrongTrans.associator _ _ _
    have step2 : @Iso ((schemeStack (AsSmall.down.obj (Xfam i)).base.left).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
        ((schemeStackMap ((Scheme.affineCover (Wsc i.1)).f i.2)).vcomp
          ((schemeStackMap (γ i.1)).vcomp ptW))
        ((schemeStackMap ((Scheme.affineCover (Wsc i.1)).f i.2)).vcomp
          ((schemeStackMap (φ i.1)).vcomp (v i.1))) :=
      Bicategory.whiskerLeftIso _ eα.symm
    have step3 : @Iso ((schemeStack (AsSmall.down.obj (Xfam i)).base.left).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Bicategory.homCategory _ _)
        ((schemeStackMap ((Scheme.affineCover (Wsc i.1)).f i.2)).vcomp
          ((schemeStackMap (φ i.1)).vcomp (v i.1)))
        ((schemeStackMap φ').vcomp (v i.1)) := by
      rw [show φ' = (Scheme.affineCover (Wsc i.1)).f i.2 ≫ φ i.1 from rfl,
        schemeStackMap_comp_eq]
      exact (Pseudofunctor.StrongTrans.associator _ _ _).symm
    exact ⟨e1 ≪≫ step1 ≪≫ step2 ≪≫ step3⟩
  have haff : IsAffine (AsSmall.down.obj (Xfam i)).base.left := by
    show IsAffine (AlgebraicGeometry.Spec _)
    infer_instance
  exact ⟨haff, V i.1, φ', v i.1, hv i.1, hα, hpres'⟩

end HodgeAtoms
