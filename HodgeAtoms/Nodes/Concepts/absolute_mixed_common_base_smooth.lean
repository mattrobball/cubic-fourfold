module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_stage_base_smooth
public import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local instance absoluteMixedCommonStrongTransCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- The first projection of the common refinement of two stable pairs over the absolute
base action is representable by algebraic spaces and smooth. -/
theorem absoluteMixedCommonFst_isRepresentableWith_smooth
    {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a c : EdidinGrahamStablePair (K := k) r v d) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (a.commonFst c (absoluteEdidinGrahamMixedSpaces q).baseAction).left := by
  exact twoFiberProductFst_isRepresentableWith_gen
    (a.toQuotient (absoluteEdidinGrahamMixedSpaces q).baseAction).left
    (c.toQuotient (absoluteEdidinGrahamMixedSpaces q).baseAction).left
    (fun _ => inferInstance) (fun _ => inferInstance)
    (c.toQuotient_isRepresentableWith_smooth (absoluteEdidinGrahamMixedSpaces q).baseAction)

/-- The second projection of the common refinement of two stable pairs over the absolute
base action is representable by algebraic spaces and smooth. -/
theorem absoluteMixedCommonSnd_isRepresentableWith_smooth
    {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a c : EdidinGrahamStablePair (K := k) r v d) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (a.commonSnd c (absoluteEdidinGrahamMixedSpaces q).baseAction).left := by
  exact twoFibreProductSnd_isRepresentableWith
    (a.toQuotient (absoluteEdidinGrahamMixedSpaces q).baseAction).left
    (c.toQuotient (absoluteEdidinGrahamMixedSpaces q).baseAction).left
    (a.toQuotient_isRepresentableWith_smooth (absoluteEdidinGrahamMixedSpaces q).baseAction)

/-- The first projection of the common refinement over the absolute base action has pure
relative dimension the representation dimension of the second stable pair. -/
theorem absoluteMixedCommonFst_isPureRelativeDimension
    {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a c : EdidinGrahamStablePair (K := k) r v d) :
    IsPureRelativeDimensionDMStacks
      (a.commonFst c (absoluteEdidinGrahamMixedSpaces q).baseAction).left c.pair.dimension := by
  let D := absoluteEdidinGrahamMixedSpaces q
  have hrep := absoluteMixedCommonFst_isRepresentableWith_smooth q a c
  intro W tW
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := hrep.2.2 W tW
    obtain ⟨π, hπ⟩ := hR
    have hπa := atlas_isRepresentable_public ⟨R.space, R.isAlgebraicSpace⟩ π.a π.isEtaleAtlas
    let p₀ : StackInGroupoids.Hom (schemeStack π.U)
        (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) :=
      (show StackInGroupoids.Hom (schemeStack π.U)
        (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) from
        HodgeAtoms.Stack.ofPresheafHom π.a)
    let p : (schemeStack π.U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (a.commonFst c D.baseAction).left tW) :=
      p₀.vcomp R.bicategoricalEquivalence.hom
    have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
      (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Etale) R.bicategoricalEquivalence p₀).1 hπa.1
    have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
      (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Surjective) R.bicategoricalEquivalence p₀).1 hπa.2
    exact ⟨π.U, p, hpE, hpS⟩
  · intro U p hpE hpS
    obtain ⟨p₁, hp₁E, hp₁S, heq₁⟩ := fst_atlas_transport
      (a.toQuotient D.baseAction).left (c.toQuotient D.baseAction).left
      (fun _ => inferInstance) tW p hpE hpS
    obtain ⟨p₂, hp₂E, hp₂S, heq₂⟩ := fst_atlas_transport
      (D.baseAction).left c.classifying.left
      (fun _ => inferInstance)
      (tW.vcomp (a.toQuotient D.baseAction).left) p₁ hp₁E hp₁S
    erw [heq₁, heq₂]
    exact (classifying_atlas_flat_and_pureDim c
      ((tW.vcomp (a.toQuotient D.baseAction).left).vcomp (D.baseAction).left)
      p₂ hp₂E hp₂S).2.1

/-- The common refinement of two stable pairs over the absolute base action is a smooth
algebraic stack of dimension `0 + dim V_a - r + dim V_c`. -/
theorem absoluteMixedCommonBase_smoothAlgebraicStack
    {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a c : EdidinGrahamStablePair (K := k) r v d) :
    SmoothAlgebraicStackOfDimension
      (a.common c (absoluteEdidinGrahamMixedSpaces q).baseAction)
      (0 + a.pair.dimension - r + c.pair.dimension) := by
  let D := absoluteEdidinGrahamMixedSpaces q
  haveI hSmoothG : Smooth (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))).hom := by
    haveI : SmoothOfRelativeDimension r
        (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))).hom :=
      splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
    exact SmoothOfRelativeDimension.smooth r _
  have hAlgBT : IsAlgebraicStack (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X :=
    quotientStackByGroupScheme_isArtin
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hAlgBT' : IsAlgebraicStack D.base.X := by
    rw [absoluteEdidinGrahamMixedSpaces_base (q := q)]
    exact hAlgBT
  have hAlg : IsAlgebraicStack (a.common c D.baseAction).X := by
    exact twoFibreProduct_isAlgebraicStack
      (a.toQuotient D.baseAction).left (c.toQuotient D.baseAction).left
      (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).1 hAlgBT'
      (absoluteMixedStageBase_smoothAlgebraicStack (q := q) c).1
  have hSmoothOver : IsSmoothOver (a.common c D.baseAction) := by
    obtain ⟨A0, hA0⟩ := (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).2.1
    let f : StackInGroupoids.Hom (a.common c D.baseAction).X (a.mixed D.baseAction).X :=
      (a.commonFst c D.baseAction).left
    have hrep := absoluteMixedCommonFst_isRepresentableWith_smooth q a c
    obtain ⟨R, hR⟩ := hrep.2.2 A0.U A0.map
    obtain ⟨π, hπ⟩ := hR
    have hfstSmooth : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A0.map) :=
      twoFibreProductFst_isRepresentableWith_of_groupoidValued hrep.1 A0.isSmooth
    have hfstSurj : IsRepresentableWith (HoldsViaSome @Surjective)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A0.map) :=
      twoFibreProductFst_isRepresentableWith_of_groupoidValued hrep.1 A0.isSurjective
    have hπa := atlas_isRepresentable_public ⟨R.space, R.isAlgebraicSpace⟩ π.a π.isEtaleAtlas
    let p₀ : StackInGroupoids.Hom (schemeStack π.U)
        (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) :=
      (show StackInGroupoids.Hom (schemeStack π.U)
        (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) from
        HodgeAtoms.Stack.ofPresheafHom π.a)
    let p' : StackInGroupoids.Hom (schemeStack π.U)
        (twoFibreProductStack f A0.map) :=
      p₀.vcomp R.bicategoricalEquivalence.hom
    have hp'E : IsRepresentableWith (HoldsViaSome @Etale) p' :=
      (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Etale) R.bicategoricalEquivalence p₀).1 hπa.1
    have hp'S : IsRepresentableWith (HoldsViaSome @Surjective) p' :=
      (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Surjective) R.bicategoricalEquivalence p₀).1 hπa.2
    let mapA : (schemeStack π.U).toSchPseudofunctor.StrongTrans
        (a.common c D.baseAction).X.toSchPseudofunctor :=
      p'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A0.map)
    have hmapSmooth : IsRepresentableWith (HoldsViaSome @Smooth) mapA :=
      compositionRepresentableEtaleSmooth p'
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A0.map) hp'E hfstSmooth
    have hmapSurj : IsRepresentableWith (HoldsViaSome @Surjective) mapA :=
      compositionRepresentableSurjective p'
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A0.map) hp'E hp'S hfstSurj
    let Anew : SmoothAtlas (a.common c D.baseAction).X.toSchPseudofunctor :=
      ⟨π.U, mapA, hmapSmooth, hmapSurj⟩
    refine ⟨Anew, ?_⟩
    let ψ : π.U ⟶ A0.U := yoneda.preimage (π.a ≫ R.toBase)
    have hψ : Smooth ψ := hπ
    have hBaseIso : R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A0.map) ≅
        HodgeAtoms.Stack.ofPresheafHom R.toBase :=
      SpaceRep.bicategoricalEquivalenceToBase R
    have hcompIso : p'.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A0.map) ≅
        HodgeAtoms.schemeStackMap ψ := by
      have h1 : (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp
          (HodgeAtoms.Stack.ofPresheafHom R.toBase) =
          HodgeAtoms.Stack.ofPresheafHom (π.a ≫ R.toBase) :=
        (HodgeAtoms.Stack.ofPresheafHom_comp_algSpace
          (A := AlgSpace.ofScheme.obj π.U)
          (B := ⟨R.space, R.isAlgebraicSpace⟩)
          (C := AlgSpace.ofScheme.obj A0.U) π.a R.toBase).symm
      have h2 : HodgeAtoms.Stack.ofPresheafHom (π.a ≫ R.toBase) =
          HodgeAtoms.schemeStackMap ψ := by
        rw [schemeStackMap_def]
        rw [show yoneda.map ψ = π.a ≫ R.toBase from yoneda.map_preimage _]
      exact (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom π.a)
          R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A0.map)) ≪≫
        Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom π.a) hBaseIso ≪≫
        eqToIso h1 ≪≫ eqToIso h2
    have hpre : yoneda.preimage (homOfStrongTrans
        (X := yoneda.obj π.U) (Y := yoneda.obj A0.U)
        (p'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A0.map))) = ψ :=
      preimage_homOfStrongTrans_vcomp_snd f A0.map p' ψ hcompIso
    have hstr := @atlasStr_of_baseChange (Spec (CommRingCat.of k))
      (a.common c D.baseAction) (a.mixed D.baseAction) f
      ⟨eqToIso (CategoryTheory.Over.w (a.commonFst c D.baseAction))⟩ A0 π.U p'
    have hAnewStr : (a.common c D.baseAction).atlasStr Anew =
        ψ ≫ (a.mixed D.baseAction).atlasStr A0 := by
      rw [← hpre]
      exact hstr
    change Smooth ((a.common c D.baseAction).atlasStr Anew)
    rw [hAnewStr]
    haveI : Smooth ψ := hψ
    haveI : Smooth ((a.mixed D.baseAction).atlasStr A0) := hA0
    infer_instance
  refine ⟨hAlg, hSmoothOver, ?_⟩
  intro x
  have hpure := absoluteMixedCommonFst_isPureRelativeDimension q a c
  have hfsm := absoluteMixedCommonFst_isRepresentableWith_smooth q a c
  have hover : Nonempty
      ((a.commonFst c D.baseAction).left.vcomp (a.mixed D.baseAction).toBase ≅
        (a.common c D.baseAction).toBase) :=
    ⟨eqToIso (CategoryTheory.Over.w (a.commonFst c D.baseAction))⟩
  have hz : HasDimensionAt (a.mixed D.baseAction)
      ⟨x.K, x.point.vcomp (a.commonFst c D.baseAction).left⟩
      (0 + a.pair.dimension - r) :=
    (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).2.2 _
  exact hasDimensionAt_add_of_smooth_of_pureRelativeDimension
    (a.commonFst c D.baseAction).left hfsm c.pair.dimension hpure hover x hz

end HodgeAtoms.Stack
