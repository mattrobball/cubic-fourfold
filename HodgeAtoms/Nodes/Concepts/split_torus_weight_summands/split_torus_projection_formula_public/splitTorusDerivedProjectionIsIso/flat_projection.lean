module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.group_projection_representable

/-!
# Pullback along the split torus projection is exact

The projection `T ×_S Y ⟶ Y` of a split torus is flat, so pullback of module sheaves along it is
exact and the derived pullback of a module in degree zero is its pullback in degree zero.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- If pullback of modules along a morphism of ringed topoi is exact, then the comparison from the
derived pullback of a module in degree zero to its pullback in degree zero is an isomorphism. -/
theorem isIso_singlePullbackComparison_of_exact
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    IsIso (ringedToposSinglePullbackComparison φ 0 M) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    exact singlePullbackComparison_homology_isIso φ 0 M
  have hadd : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have hsource : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((Sheaf.ringedToposTotalLeftPullback R S φ).obj
        ((DerivedCategory.singleFunctor _ 0).obj M))) := by
    obtain ⟨e, -⟩ := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec
      ((CochainComplex.singleFunctor _ 0).obj M) n
    have hz : IsZero (((CochainComplex.singleFunctor
        (SheafOfModules.{w} (ringCatSheaf R)) 0).obj M).homology n) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn)
    exact (((Sheaf.modulePullback R S φ).map_isZero hz).of_iso e).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
        ((Sheaf.ringedToposTotalLeftPullback R S φ).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)))
  have htarget : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((DerivedCategory.singleFunctor _ 0).obj ((Sheaf.modulePullback R S φ).obj M))) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        ((Sheaf.modulePullback R S φ).obj M) n hn)).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app ((Sheaf.modulePullback R S φ).obj M)) ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app _)
  exact ⟨0, hsource.eq_of_src _ _, htarget.eq_of_src _ _⟩

/-- If pullback of modules along a morphism of ringed topoi is exact, then derived pullback commutes
with taking cohomology sheaves. -/
theorem nonempty_homology_totalLeftPullback_iso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj
        ((Sheaf.ringedToposTotalLeftPullback R S φ).obj X) ≅
      (Sheaf.modulePullback R S φ).obj ((DerivedCategory.homologyFunctor _ n).obj X)) := by
  have hadd : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have : (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  let Z := (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).objPreimage X
  let i := (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).objObjPreimageIso X
  obtain ⟨e, -⟩ := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec Z n
  exact ⟨(DerivedCategory.homologyFunctor _ n).mapIso
      ((Sheaf.ringedToposTotalLeftPullback R S φ).mapIso i.symm) ≪≫ e ≪≫
    (Sheaf.modulePullback R S φ).mapIso
      (((DerivedCategory.homologyFunctorFactors _ n).app Z).symm ≪≫
        (DerivedCategory.homologyFunctor _ n).mapIso i)⟩

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne–Mumford stack over `S` and
`p : T ×_S Y ⟶ Y` the projection. Pullback of module sheaves along `p` is exact. -/
theorem splitTorus_projection_pullback_exact {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X) :
    PreservesFiniteLimits (Sheaf.modulePullback
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP)) ∧
      PreservesFiniteColimits (Sheaf.modulePullback
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP)) := by
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Y) := by
    refine groupSchemeActionProjection_isRepresentableWith _ Y _ fun Z g => ?_
    refine ⟨⟨_, 𝟙 _, EtaleAtlas.of_isIso _⟩, ?_⟩
    change AlgebraicGeometry.Flat (yoneda.preimage (𝟙 _ ≫ yoneda.map
      (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom g)))
    rw [Category.id_comp, yoneda.preimage_map]
    infer_instance
  let φ := inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor
    (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  exact (Sheaf.modulePullback_preserves_flat _ _ φ).2
    (representableFlat_induces_ringedToposFlat _ hY hP hflat)

end HodgeAtoms
