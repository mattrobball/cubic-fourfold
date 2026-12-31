module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalPastedOuterSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private def schemePullbackNodalChart {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (V : NodalSchemeChart f) (S₀ : Scheme.{u}) [CompactSpace S₀] [QuasiSeparatedSpace S₀]
    (m : S₀ ⟶ V.base) :
    NodalSchemeChart (schemeStackMap V.family) := by
  letI := V.prestable
  have hpb := HodgeAtoms.Stack.schemePullbackIsTwoCartesian (IsPullback.of_hasPullback V.family m)
  exact
    { base := S₀
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := pullback V.family m
      toBase := schemeStackMap m
      toCurve := schemeStackMap (pullback.fst V.family m)
      family := pullback.snd V.family m
      prestable := inferInstance
      cartesian := TwoCartesianSquareAt.mk hpb.choose
        hpb.choose_spec.1 hpb.choose_spec.2.1 hpb.choose_spec.2.2 }

private def baseChangeNodalChart {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (V : NodalSchemeChart f) (S₀ : Scheme.{u}) [CompactSpace S₀] [QuasiSeparatedSpace S₀]
    (m : S₀ ⟶ V.base) :
    NodalSchemeChart f := by
  letI := V.prestable
  let Vpb := schemePullbackNodalChart V S₀ m
  let houter := nodalPastedOuterSquare V.cartesian Vpb
  exact
    { base := S₀
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := pullback V.family m
      toBase := (schemeStackMap m).vcomp V.toBase
      toCurve := (schemeStackMap (pullback.fst V.family m)).vcomp V.toCurve
      family := pullback.snd V.family m
      prestable := inferInstance
      cartesian := houter.choose }

private def baseChangeNodalChartRefinement {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (V : NodalSchemeChart f) (S₀ : Scheme.{u})
    [CompactSpace S₀] [QuasiSeparatedSpace S₀] (m : S₀ ⟶ V.base) :
    NodalChartRefinement V (baseChangeNodalChart V S₀ m) where
  baseMap := m
  curveMap := pullback.fst V.family m
  cartesian := IsPullback.of_hasPullback V.family m
  baseCell := @Iso.refl _ Pseudofunctor.StrongTrans.homCategory ((schemeStackMap m).vcomp V.toBase)
  curveCell := @Iso.refl _ Pseudofunctor.StrongTrans.homCategory
    ((schemeStackMap (pullback.fst V.family m)).vcomp V.toCurve)
  coheres := by
    let Vpb := schemePullbackNodalChart V S₀ m
    have houter := (nodalPastedOuterSquare V.cartesian Vpb).choose_spec
    have hcell_eq : cartesianSquareCell Vpb.cartesian =
        schemeNodalSquareCell (IsPullback.of_hasPullback V.family m) := by
      apply Iso.ext
      ext ⟨T⟩ ⟨x⟩
      exact Discrete.hom_eq
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
    refine (congrArg Iso.hom houter).trans ?_
    rw [hcell_eq]
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm)

/-- The chart-level base-change line isomorphism on any target nodal scheme chart `V`,
built from `nodalPastedOuterSquare`, the étale module composition isomorphism, and the
chart line identifications of `D` and `D'`. -/
def nodalSquareLine_chartIso
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V : NodalSchemeChart p) :
    (P(E[V.toCurve, hY, DM[V.curve]])).obj ((P(E[k, hX, hY])).obj D.data.line) ≅
      (P(E[V.toCurve, hY, DM[V.curve]])).obj D'.data.line :=
  let outerV := (nodalPastedOuterSquare sq V).choose
  let U : NodalSchemeChart f :=
    ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, V.toBase.vcomp a, V.toCurve.vcomp k,
      V.family, V.prestable, outerV⟩
  (etaleModuleCompIso k V.toCurve hX hY DM[V.curve]).symm.app D.data.line ≪≫
    (D.data.chart U).line ≪≫ (D'.data.chart V).line.symm

private theorem nodalSquareLine_chartIso_hom
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V : NodalSchemeChart p) :
    (nodalSquareLine_chartIso sq hX hS hY hT D D' V).hom =
      (etaleModuleCompIso k V.toCurve hX hY DM[V.curve]).inv.app D.data.line ≫
        D.lineOnCompositeChart V (nodalPastedOuterSquare sq V).choose ≫
        (D'.data.chart V).line.inv := by
  rw [NodalTraceDescent.lineOnCompositeChart_def]
  rfl

private theorem nodalSquareLine_chartIso_refinement_compat
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    {V W : NodalSchemeChart p} (ref : NodalChartRefinement V W) :
    (((etaleModuleCompIso V.toCurve (schemeStackMap ref.curveMap) hY DM[V.curve]
        DM[W.curve]).symm ≪≫
        etaleModuleTwoIso ref.curveCell hY DM[W.curve]).inv.app
          ((P(E[k, hX, hY])).obj D.data.line)) ≫
      (P(E[schemeStackMap ref.curveMap, DM[V.curve], DM[W.curve]])).map
        (nodalSquareLine_chartIso sq hX hS hY hT D D' V).hom ≫
      (((etaleModuleCompIso V.toCurve (schemeStackMap ref.curveMap) hY DM[V.curve]
        DM[W.curve]).symm ≪≫
        etaleModuleTwoIso ref.curveCell hY DM[W.curve]).hom.app D'.data.line) =
    (nodalSquareLine_chartIso sq hX hS hY hT D D' W).hom := by
  rw [nodalSquareLine_chartIso_hom, nodalSquareLine_chartIso_hom]
  exact nodalSquareLine_refinement_compat sq hX hS hY hT D D' ref
    (nodalPastedOuterSquare sq V).choose (nodalPastedOuterSquare sq W).choose
    (nodalPastedOuterSquare sq V).choose_spec (nodalPastedOuterSquare sq W).choose_spec

private def nodalSquareLine_overlap_baseCell {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u})
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve)) :
    Cell(schemeStack S₀, T;
      (schemeStackMap (c₂ ≫ V₂.family)).vcomp V₂.toBase,
      (schemeStackMap (c₁ ≫ V₁.family)).vcomp V₁.toBase) :=
  Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (schemeStackMap_comp_eq c₂ V₂.family))
      V₂.toBase ≪≫
    Pseudofunctor.StrongTrans.associator (schemeStackMap c₂) (schemeStackMap V₂.family) V₂.toBase ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap c₂)
      (cartesianSquareCell V₂.cartesian).symm ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap c₂) V₂.toCurve p).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₂.symm p ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₁ p ≪≫
    Pseudofunctor.StrongTrans.associator (schemeStackMap c₁) V₁.toCurve p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap c₁)
      (cartesianSquareCell V₁.cartesian) ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap c₁) (schemeStackMap V₁.family)
      V₁.toBase).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (schemeStackMap_comp_eq c₁ V₁.family).symm) V₁.toBase

private theorem stApp_trans {A B : SchPseudofunctor.{u}} {f g h : A ⟶ B}
    (α : f ≅ g) (β : g ≅ h) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj T) :
    ((α ≪≫ β).hom.as.app T).toNatTrans.app x =
      (α.hom.as.app T).toNatTrans.app x ≫ (β.hom.as.app T).toNatTrans.app x :=
  rfl

private theorem stApp_whiskerLeft {A B C : SchPseudofunctor.{u}} (f : A ⟶ B) {g h : B ⟶ C}
    (α : g ≅ h) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj T) :
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f α).hom.as.app T).toNatTrans.app x =
      (α.hom.as.app T).toNatTrans.app ((f.app T).toFunctor.obj x) :=
  rfl

private theorem stApp_whiskerRight {A B C : SchPseudofunctor.{u}} {f g : A ⟶ B}
    (α : f ≅ g) (h : B ⟶ C) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj T) :
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α h).hom.as.app T).toNatTrans.app x =
      (h.app T).toFunctor.map ((α.hom.as.app T).toNatTrans.app x) :=
  rfl

private theorem stApp_assoc_hom {A B C D : SchPseudofunctor.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj T) :
    ((Pseudofunctor.StrongTrans.associator f g h).hom.as.app T).toNatTrans.app x = 𝟙 _ :=
  rfl

private theorem stApp_assoc_inv {A B C D : SchPseudofunctor.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj T) :
    ((Pseudofunctor.StrongTrans.associator f g h).inv.as.app T).toNatTrans.app x = 𝟙 _ :=
  rfl

private theorem nodalSquareLine_overlap_baseCell_pt {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u})
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve))
    (U : Scheme.{u}) (t : U ⟶ S₀) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂) ⟨op U⟩)).app
        (ULift.up (Discrete.mk t))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (cartesianSquareCell V₂.cartesian) ⟨op U⟩)).app
          (ULift.up (Discrete.mk (t ≫ c₂)))).inv ≫
        (p.app ⟨op U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).inv ≫
        (p.app ⟨op U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
          (ULift.up (Discrete.mk (t ≫ c₁)))).hom := by
  have h1 :
      ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (schemeStackMap_comp_eq c₂ V₂.family)).hom.as.app ⟨op U⟩).toNatTrans.app
        (ULift.up (Discrete.mk t)) = 𝟙 _ := Discrete.hom_eq
  have h2 :
      ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (schemeStackMap_comp_eq c₁ V₁.family).symm).hom.as.app ⟨op U⟩).toNatTrans.app
        (ULift.up (Discrete.mk t)) = 𝟙 _ := Discrete.hom_eq
  simp only [Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
  dsimp only [nodalSquareLine_overlap_baseCell]
  rw [stApp_trans, stApp_trans, stApp_trans, stApp_trans, stApp_trans, stApp_trans,
    stApp_trans, stApp_trans, stApp_trans]
  simp only [stApp_whiskerRight, stApp_whiskerLeft, stApp_assoc_hom, Iso.symm_hom,
    stApp_assoc_inv, h1, h2]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  erw [Category.comp_id]
  rfl

private theorem nodalSquareLine_overlap_sec_coh_pt {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u})
    [IsAffine S₀] (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve))
    (ref₂ : NodalChartRefinement V₂ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)))
    (href₂_base : ref₂.baseMap = c₂ ≫ V₂.family)
    (href₂_cell : HEq ref₂.baseCell
      (nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂))
    (σ : S₀ ⟶ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).curve)
    (hσ₁ : σ ≫ (baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)).curveMap = c₁)
    (hσ_fam : σ ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family = 𝟙 S₀)
    (θ : Cell(schemeStack S₀, Y; v₀,
      (schemeStackMap σ).vcomp (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).toCurve))
    (hθ_pt : ∀ (U : Scheme.{u}) (t : U ⟶ S₀),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom ≫
        (V₁.toCurve.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g))
            (show t ≫ c₁ = (t ≫ σ) ≫
                (baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)).curveMap by
              rw [Category.assoc, hσ₁]))))
    (hc_fam : (σ ≫ ref₂.curveMap) ≫ V₂.family = c₂ ≫ V₂.family)
    (U : Scheme.{u}) (t : U ⟶ S₀) :
    let δ : Cell(schemeStack S₀, Y;
        (schemeStackMap (σ ≫ ref₂.curveMap)).vcomp V₂.toCurve,
        (schemeStackMap c₂).vcomp V₂.toCurve) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            (schemeStackMap_comp_eq σ ref₂.curveMap)) V₂.toCurve ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
          V₂.toCurve ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ) ref₂.curveCell ≪≫
        θ.symm ≪≫ e₂
    (p.app ⟨op U⟩).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
        ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).hom =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
      ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ (σ ≫ ref₂.curveMap))))).hom ≫
    (V₂.toBase.app ⟨op U⟩).toFunctor.map
      (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
        (show (t ≫ (σ ≫ ref₂.curveMap)) ≫ V₂.family = (t ≫ c₂) ≫ V₂.family by
          rw [Category.assoc, hc_fam, Category.assoc]))) := by
    intro δ
    let ref₁ := baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)
    have h1 : (t ≫ σ) ≫ ref₁.curveMap = t ≫ c₁ := by rw [Category.assoc, hσ₁]
    have h2 : (t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family = t := by
      rw [Category.assoc, hσ_fam, Category.comp_id]
    have hθ_inv :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).inv =
        (V₁.toCurve.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) h1)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).inv := by
      have hstep : ∀ (a : U ⟶ V₁.curve) (ha : a = t ≫ c₁)
          (θt : (v₀.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
            (V₁.toCurve.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk a))),
          θt.hom = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom ≫
            (V₁.toCurve.app ⟨op U⟩).toFunctor.map
              (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) ha.symm)) →
          θt.inv = (V₁.toCurve.app ⟨op U⟩).toFunctor.map
              (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) ha)) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv := by
        intro a ha θt hθt
        subst ha
        rw [eqToHom_refl, CategoryTheory.Functor.map_id] at hθt
        have hθt' : θt.hom = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom := hθt.trans (Category.comp_id _)
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        have hθ_inv_eq : θt.inv =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv :=
          (cancel_epi θt.hom).mp ((Iso.hom_inv_id θt).trans
            ((Iso.hom_inv_id _).symm.trans (congrArg (· ≫ _) hθt'.symm)))
        exact hθ_inv_eq.trans (Category.id_comp _).symm
      exact hstep ((t ≫ σ) ≫ ref₁.curveMap) h1
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))) (hθ_pt U t)
    have hδ_pt :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₂.curveCell ⟨op U⟩)).app
            (ULift.up (Discrete.mk (t ≫ σ)))).hom ≫
          (V₁.toCurve.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) h1)) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).inv ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom := by
      have hsc : ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (schemeStackMap_comp_eq σ ref₂.curveMap)).hom.as.app ⟨op U⟩).toNatTrans.app
          (ULift.up (Discrete.mk t)) = 𝟙 _ := Discrete.hom_eq
      simp only [Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
      dsimp only [δ]
      rw [stApp_trans, stApp_trans, stApp_trans, stApp_trans,
        stApp_whiskerRight, stApp_assoc_hom, stApp_whiskerLeft, hsc]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
      have hθ_inv' : (θ.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk t)) =
          (V₁.toCurve.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) h1)) ≫
          (e₁.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk t)) := by
        simpa only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          using hθ_inv
      change (ref₂.curveCell.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ σ))) ≫
          (θ.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk t)) ≫
          (e₂.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk t)) = _
      erw [hθ_inv', Category.assoc]
    have href1_pt := refinement_coheres_pt V₁ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family))
      ref₁.baseMap ref₁.curveMap ref₁.cartesian.w ref₁.baseCell ref₁.curveCell
      (schemeNodalSquareCell ref₁.cartesian) (congrArg Iso.hom ref₁.coheres) U (t ≫ σ)
    have h2_base : (t ≫ c₁) ≫ V₁.family =
        ((t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family) ≫ ref₁.baseMap := by
      rw [h2]; exact Category.assoc t c₁ V₁.family
    have hcW_pt :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (cartesianSquareCell (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).cartesian)
            ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ σ)))).hom =
          (p.app ⟨op U⟩).toFunctor.map
            ((V₁.toCurve.app ⟨op U⟩).toFunctor.map
              (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) h1))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
            (ULift.up (Discrete.mk (t ≫ c₁)))).hom ≫
          (V₁.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g)) h2_base)) := by
      have hcurve1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₁.curveCell
          ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ σ)))).hom = 𝟙 _ := by
        simp only [ref₁, baseChangeNodalChartRefinement, Iso.app_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom, Iso.refl_hom]
        rfl
      have hbase1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₁.baseCell
          ⟨op U⟩)).app (ULift.up (Discrete.mk ((t ≫ σ) ≫
            (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family)))).hom = 𝟙 _ := by
        simp only [ref₁, baseChangeNodalChartRefinement, Iso.app_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom, Iso.refl_hom]
        rfl
      rw [hcurve1, CategoryTheory.Functor.map_id, Category.id_comp, hbase1] at href1_pt
      have href1_pt' := href1_pt.trans (congrArg (_ ≫ ·) (Category.comp_id _))
      have hstep : ∀ (a : U ⟶ V₁.curve) (ha : a = t ≫ c₁)
          (s : U ⟶ S₀) (hs : s = t),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
            (ULift.up (Discrete.mk a))).hom ≫
          (V₁.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g))
              (show a ≫ V₁.family = s ≫ (c₁ ≫ V₁.family) by rw [ha, hs, Category.assoc]))) =
          (p.app ⟨op U⟩).toFunctor.map
            ((V₁.toCurve.app ⟨op U⟩).toFunctor.map
              (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) ha))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
            (ULift.up (Discrete.mk (t ≫ c₁)))).hom ≫
          (V₁.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g))
              (show (t ≫ c₁) ≫ V₁.family = s ≫ (c₁ ≫ V₁.family) by rw [hs, Category.assoc]))) := by
        intro a ha s hs
        subst ha hs
        have htr : (p.app ⟨op U⟩).toFunctor.map ((V₁.toCurve.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g))
              (rfl : s ≫ c₁ = s ≫ c₁)))) = 𝟙 _ := by
          rw [eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) htr.symm)
      exact href1_pt'.trans (hstep ((t ≫ σ) ≫ ref₁.curveMap) h1
        ((t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family) h2)
    have href2_pt := refinement_coheres_pt V₂ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family))
      ref₂.baseMap ref₂.curveMap ref₂.cartesian.w ref₂.baseCell ref₂.curveCell
      (schemeNodalSquareCell ref₂.cartesian) (congrArg Iso.hom ref₂.coheres) U (t ≫ σ)
    have hbase2_pt :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₂.baseCell ⟨op U⟩)).app
          (ULift.up (Discrete.mk ((t ≫ σ) ≫
            (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family)))).hom =
        (V₂.toBase.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
            (show ((t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family) ≫ ref₂.baseMap =
              (t ≫ c₂) ≫ V₂.family by
              rw [h2, href₂_base, Category.assoc]))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (cartesianSquareCell V₂.cartesian) ⟨op U⟩)).app
          (ULift.up (Discrete.mk (t ≫ c₂)))).inv ≫
        (p.app ⟨op U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).inv ≫
        (p.app ⟨op U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
          (ULift.up (Discrete.mk (t ≫ c₁)))).hom ≫
        (V₁.toBase.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g)) h2_base)) := by
      have hstep : ∀ (b : S₀ ⟶ V₂.base) (hb : b = c₂ ≫ V₂.family)
          (bc : Cell(schemeStack S₀, T; (schemeStackMap b).vcomp V₂.toBase,
            (schemeStackMap (c₁ ≫ V₁.family)).vcomp V₁.toBase))
          (hbc : HEq bc (nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂))
          (s : U ⟶ S₀) (hs : s = t),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp bc ⟨op U⟩)).app
            (ULift.up (Discrete.mk s))).hom =
          (V₂.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
              (show s ≫ b = (t ≫ c₂) ≫ V₂.family by rw [hb, hs, Category.assoc]))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂) ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom ≫
          (V₁.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g))
              (show (t ≫ c₁) ≫ V₁.family = s ≫ (c₁ ≫ V₁.family) by rw [hs, Category.assoc]))) := by
        intro b hb bc hbc s hs
        subst hb hs
        cases eq_of_heq hbc
        have hL : (V₂.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
              (show s ≫ c₂ ≫ V₂.family = (s ≫ c₂) ≫ V₂.family by rw [Category.assoc]))) = 𝟙 _ := by
          rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        have hR : (V₁.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g))
              (show (s ≫ c₁) ≫ V₁.family = s ≫ c₁ ≫ V₁.family by rw [Category.assoc]))) = 𝟙 _ := by
          rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        rw [hL, hR]
        exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
      rw [hstep ref₂.baseMap href₂_base ref₂.baseCell href₂_cell _ h2,
        nodalSquareLine_overlap_baseCell_pt V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂ U t]
      simp only [Category.assoc]
    rw [hcW_pt, hbase2_pt] at href2_pt
    have hcomp_eq :
        (V₂.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
              (show ((t ≫ σ) ≫ ref₂.curveMap) ≫ V₂.family =
                ((t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family) ≫ ref₂.baseMap by
                rw [Category.assoc, ref₂.cartesian.w, ← Category.assoc]))) ≫
          (V₂.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
              (show ((t ≫ σ) ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family) ≫ ref₂.baseMap =
                (t ≫ c₂) ≫ V₂.family by
                rw [h2, href₂_base, Category.assoc]))) =
        (V₂.toBase.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
            (show (t ≫ (σ ≫ ref₂.curveMap)) ≫ V₂.family = (t ≫ c₂) ≫ V₂.family by
              rw [Category.assoc, hc_fam, Category.assoc]))) := by
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      exact Discrete.hom_eq
    have hV2_cancel :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
          ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ (σ ≫ ref₂.curveMap))))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
          ⟨op U⟩)).app (ULift.up (Discrete.mk ((t ≫ σ) ≫ ref₂.curveMap)))).hom := by
      congr 1
    have hmid :
        (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₂.curveCell ⟨op U⟩)).app
              (ULift.up (Discrete.mk (t ≫ σ)))).hom ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((V₁.toCurve.app ⟨op U⟩).toFunctor.map
              (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g)) h1))) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
            ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ (σ ≫ ref₂.curveMap))))).hom ≫
          (V₂.toBase.app ⟨op U⟩).toFunctor.map
            (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
              (show (t ≫ (σ ≫ ref₂.curveMap)) ≫ V₂.family = (t ≫ c₂) ≫ V₂.family by
                rw [Category.assoc, hc_fam, Category.assoc]))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
            ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom := by
      apply (cancel_mono (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (cartesianSquareCell V₁.cartesian) ⟨op U⟩)).app
        (ULift.up (Discrete.mk (t ≫ c₁)))).hom ≫
        (V₁.toBase.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.base => ULift.up (Discrete.mk g)) h2_base)))).mp
      simp only [Category.assoc] at href2_pt ⊢
      rw [href2_pt, hV2_cancel]
      rw [← Category.assoc ((V₂.toBase.app ⟨op U⟩).toFunctor.map _), hcomp_eq]
    rw [hδ_pt, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    rw [← Category.assoc ((p.app ⟨op U⟩).toFunctor.map
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ref₂.curveCell ⟨op U⟩)).app _).hom),
      hmid]
    simp only [Category.assoc]
    have htail :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
            ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
            ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).hom = 𝟙 _ := by
      have he1 :
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      have he2 :
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).inv ≫
          (p.app ⟨op U⟩).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op U⟩)).app
              (ULift.up (Discrete.mk t))).hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rw [reassoc_of% he1, reassoc_of% he2, Iso.inv_hom_id]
    exact (congrArg (fun z => _ ≫ _ ≫ z) htail).trans (congrArg (_ ≫ ·) (Category.comp_id _))

private theorem nodalSquareLine_overlap_sec_coh_of_hcoh {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (V₂ W : NodalSchemeChart p) (S₀ : Scheme.{u})
    [IsAffine S₀] (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₂ : S₀ ⟶ V₂.curve)
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve))
    (ref₂ : NodalChartRefinement V₂ W)
    (σ : S₀ ⟶ W.curve)
    (θ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap σ).vcomp W.toCurve))
    (hc_fam : (σ ≫ ref₂.curveMap) ≫ V₂.family = c₂ ≫ V₂.family)
    (hcoh : ∀ (U : Scheme.{u}) (t : U ⟶ S₀),
      let δ : Cell(schemeStack S₀, Y;
          (schemeStackMap (σ ≫ ref₂.curveMap)).vcomp V₂.toCurve,
          (schemeStackMap c₂).vcomp V₂.toCurve) :=
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
              (schemeStackMap_comp_eq σ ref₂.curveMap)) V₂.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
            V₂.toCurve ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ) ref₂.curveCell ≪≫
          θ.symm ≪≫ e₂
      (p.app ⟨op U⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op U⟩)).app
            (ULift.up (Discrete.mk t))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
          ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ c₂)))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V₂.cartesian)
        ⟨op U⟩)).app (ULift.up (Discrete.mk (t ≫ (σ ≫ ref₂.curveMap))))).hom ≫
      (V₂.toBase.app ⟨op U⟩).toFunctor.map
        (eqToHom (congrArg (fun g : U ⟶ V₂.base => ULift.up (Discrete.mk g))
          (show (t ≫ (σ ≫ ref₂.curveMap)) ≫ V₂.family = (t ≫ c₂) ≫ V₂.family by
            rw [Category.assoc, hc_fam, Category.assoc])))) :
    ∃ (hσ₂ : σ ≫ ref₂.curveMap = c₂),
      let μ₂ : Cell(schemeStack S₀, schemeStack V₂.curve;
          schemeStackMap c₂, (schemeStackMap σ).vcomp (schemeStackMap ref₂.curveMap)) :=
        @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          ((congrArg schemeStackMap hσ₂.symm).trans (schemeStackMap_comp_eq σ ref₂.curveMap))
      e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₂ V₂.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
            V₂.toCurve =
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ)
          ref₂.curveCell.symm := by
  let δ : Cell(schemeStack S₀, Y;
      (schemeStackMap (σ ≫ ref₂.curveMap)).vcomp V₂.toCurve,
      (schemeStackMap c₂).vcomp V₂.toCurve) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (schemeStackMap_comp_eq σ ref₂.curveMap)) V₂.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
        V₂.toCurve ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ) ref₂.curveCell ≪≫
      θ.symm ≪≫ e₂
  obtain ⟨hσ₂, hδ⟩ := nodalChart_section_unique_of_coherence V₂ S₀ (σ ≫ ref₂.curveMap) c₂
    hc_fam δ hcoh
  clear hcoh hc_fam
  subst c₂
  refine ⟨rfl, ?_⟩
  intro μ₂
  have cancel {C : Type (u + 1)} [Category.{u + 1} C] {a b c d e : C}
      (l : a ≅ b) (m : b ≅ c) (n : c ≅ d) (i : e ≅ d) (j : e ≅ a)
      (h : l ≪≫ m ≪≫ n ≪≫ i.symm ≪≫ j = Iso.refl a) :
      j ≪≫ l ≪≫ m = i ≪≫ n.symm := by
    have h' := congrArg (fun z => i ≪≫ n.symm ≪≫ m.symm ≪≫ l.symm ≪≫ z ≪≫ l ≪≫ m) h
    ext
    simpa only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id, Iso.hom_inv_id] using congrArg Iso.hom h'
  exact cancel (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₂ V₂.toCurve)
    (Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
      V₂.toCurve)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ) ref₂.curveCell)
    θ e₂ hδ

private theorem nodalSquareLine_overlap_sec_coh {Y T : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y T} (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u})
    [IsAffine S₀] (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve))
    (ref₂ : NodalChartRefinement V₂ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)))
    (href₂_base : ref₂.baseMap = c₂ ≫ V₂.family)
    (href₂_cell : HEq ref₂.baseCell
      (nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂))
    (σ : S₀ ⟶ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).curve)
    (hσ₁ : σ ≫ (baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)).curveMap = c₁)
    (hσ_fam : σ ≫ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).family = 𝟙 S₀)
    (θ : Cell(schemeStack S₀, Y; v₀,
      (schemeStackMap σ).vcomp (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)).toCurve))
    (hθ_pt : ∀ (U : Scheme.{u}) (t : U ⟶ S₀),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom ≫
        (V₁.toCurve.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g))
            (show t ≫ c₁ = (t ≫ σ) ≫
                (baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)).curveMap by
              rw [Category.assoc, hσ₁])))) :
    ∃ (hσ₂ : σ ≫ ref₂.curveMap = c₂),
      let μ₂ : Cell(schemeStack S₀, schemeStack V₂.curve;
          schemeStackMap c₂, (schemeStackMap σ).vcomp (schemeStackMap ref₂.curveMap)) :=
        @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          ((congrArg schemeStackMap hσ₂.symm).trans (schemeStackMap_comp_eq σ ref₂.curveMap))
      e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₂ V₂.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
            V₂.toCurve =
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ)
          ref₂.curveCell.symm := by
  have hc_fam : (σ ≫ ref₂.curveMap) ≫ V₂.family = c₂ ≫ V₂.family := by
    rw [Category.assoc, ref₂.cartesian.w, ← Category.assoc, hσ_fam, Category.id_comp, href₂_base]
  exact nodalSquareLine_overlap_sec_coh_of_hcoh V₂ (baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family))
    S₀ v₀ c₂ e₂ ref₂ σ θ hc_fam
    (nodalSquareLine_overlap_sec_coh_pt V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂
      ref₂ href₂_base href₂_cell σ hσ₁ hσ_fam θ hθ_pt hc_fam)

private theorem nodalSquareLine_overlap_paste_eq
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V₁ V₂ W : NodalSchemeChart p) (S₀ : Scheme.{u})
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve))
    (ref₁ : NodalChartRefinement V₁ W) (ref₂ : NodalChartRefinement V₂ W)
    (σ : S₀ ⟶ W.curve)
    (θ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap σ).vcomp W.toCurve))
    (μ₁ : Cell(schemeStack S₀, schemeStack V₁.curve;
      schemeStackMap c₁, (schemeStackMap σ).vcomp (schemeStackMap ref₁.curveMap)))
    (μ₂ : Cell(schemeStack S₀, schemeStack V₂.curve;
      schemeStackMap c₂, (schemeStackMap σ).vcomp (schemeStackMap ref₂.curveMap)))
    (hpaste₁ :
      e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₁ V₁.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₁.curveMap)
            V₁.toCurve =
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ)
          ref₁.curveCell.symm)
    (hpaste₂ :
      e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₂ V₂.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₂.curveMap)
            V₂.toCurve =
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ)
          ref₂.curveCell.symm) :
    let L := (P(E[k, hX, hY])).obj D.data.line
    let M := D'.data.line
    let tri₁ := (etaleModuleCompIso V₁.toCurve (schemeStackMap c₁) hY DM[V₁.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₁.symm hY DM[S₀]
    let tri₂ := (etaleModuleCompIso V₂.toCurve (schemeStackMap c₂) hY DM[V₂.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₂.symm hY DM[S₀]
    tri₁.inv.app L ≫
        (P(E[schemeStackMap c₁, DM[V₁.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom ≫
        tri₁.hom.app M =
      tri₂.inv.app L ≫
        (P(E[schemeStackMap c₂, DM[V₂.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom ≫
        tri₂.hom.app M := by
  intro L M tri₁ tri₂
  have hcompat₁ := nodalSquareLine_chartIso_refinement_compat sq hX hS hY hT D D' ref₁
  have hcompat₂ := nodalSquareLine_chartIso_refinement_compat sq hX hS hY hT D D' ref₂
  let triW := (etaleModuleCompIso W.toCurve (schemeStackMap σ) hY DM[W.curve] DM[S₀]).symm ≪≫
    etaleModuleTwoIso θ.symm hY DM[S₀]
  have hLHS := etaleModuleTriangle_paste_eq
    (Y := schemeStack V₁.curve) (Z := schemeStack W.curve) (W := schemeStack S₀)
    hY DM[V₁.curve] DM[W.curve] DM[S₀]
    V₁.toCurve (schemeStackMap ref₁.curveMap) ref₁.curveCell.symm
    (schemeStackMap σ) μ₁ θ e₁ hpaste₁
    (L := L) (M := M) (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom
  have hRHS := etaleModuleTriangle_paste_eq
    (Y := schemeStack V₂.curve) (Z := schemeStack W.curve) (W := schemeStack S₀)
    hY DM[V₂.curve] DM[W.curve] DM[S₀]
    V₂.toCurve (schemeStackMap ref₂.curveMap) ref₂.curveCell.symm
    (schemeStackMap σ) μ₂ θ e₂ hpaste₂
    (L := L) (M := M) (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom
  have hLHS' :
      tri₁.inv.app L ≫
          (P(E[schemeStackMap c₁, DM[V₁.curve], DM[S₀]])).map
            (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom ≫
          tri₁.hom.app M =
        triW.inv.app L ≫
          (P(E[schemeStackMap σ, DM[W.curve], DM[S₀]])).map
            (nodalSquareLine_chartIso sq hX hS hY hT D D' W).hom ≫
          triW.hom.app M :=
    hLHS.trans (congrArg (fun φ => triW.inv.app L ≫
      (P(E[schemeStackMap σ, DM[W.curve], DM[S₀]])).map φ ≫ triW.hom.app M) hcompat₁)
  have hRHS' :
      tri₂.inv.app L ≫
          (P(E[schemeStackMap c₂, DM[V₂.curve], DM[S₀]])).map
            (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom ≫
          tri₂.hom.app M =
        triW.inv.app L ≫
          (P(E[schemeStackMap σ, DM[W.curve], DM[S₀]])).map
            (nodalSquareLine_chartIso sq hX hS hY hT D D' W).hom ≫
          triW.hom.app M :=
    hRHS.trans (congrArg (fun φ => triW.inv.app L ≫
      (P(E[schemeStackMap σ, DM[W.curve], DM[S₀]])).map φ ≫ triW.hom.app M) hcompat₂)
  exact hLHS'.trans hRHS'.symm

private theorem nodalSquareLine_overlap_eq_maps
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u}) [IsAffine S₀]
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (e₁ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₁).vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap c₂).vcomp V₂.toCurve)) :
    let L := (P(E[k, hX, hY])).obj D.data.line
    let M := D'.data.line
    let tri₁ := (etaleModuleCompIso V₁.toCurve (schemeStackMap c₁) hY DM[V₁.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₁.symm hY DM[S₀]
    let tri₂ := (etaleModuleCompIso V₂.toCurve (schemeStackMap c₂) hY DM[V₂.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₂.symm hY DM[S₀]
    tri₁.inv.app L ≫
        (P(E[schemeStackMap c₁, DM[V₁.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom ≫
        tri₁.hom.app M =
      tri₂.inv.app L ≫
        (P(E[schemeStackMap c₂, DM[V₂.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom ≫
        tri₂.hom.app M := by
  intro L M tri₁ tri₂
  let W := baseChangeNodalChart V₁ S₀ (c₁ ≫ V₁.family)
  let ref₁ := baseChangeNodalChartRefinement V₁ S₀ (c₁ ≫ V₁.family)
  let β := nodalSquareLine_overlap_baseCell V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂
  obtain ⟨k₂, sq₂, cCell₂, hcoh₂⟩ :=
    exists_nodalChartRefinement_of_baseMap V₂ W (c₂ ≫ V₂.family) β
  let ref₂ : NodalChartRefinement V₂ W := ⟨c₂ ≫ V₂.family, k₂, sq₂, β, cCell₂, hcoh₂⟩
  let σ : S₀ ⟶ W.curve := pullback.lift c₁ (𝟙 S₀) (by simp)
  have hσ₁ : σ ≫ ref₁.curveMap = c₁ := pullback.lift_fst _ _ _
  have hσ_fam : σ ≫ W.family = 𝟙 S₀ := pullback.lift_snd _ _ _
  let μ₁ : Cell(schemeStack S₀, schemeStack V₁.curve;
      schemeStackMap c₁, (schemeStackMap σ).vcomp (schemeStackMap ref₁.curveMap)) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      ((congrArg schemeStackMap hσ₁.symm).trans (schemeStackMap_comp_eq σ ref₁.curveMap))
  let θ : Cell(schemeStack S₀, Y; v₀, (schemeStackMap σ).vcomp W.toCurve) :=
    e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₁ V₁.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₁.curveMap)
        V₁.toCurve
  have hpaste₁ :
      e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ₁ V₁.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap σ) (schemeStackMap ref₁.curveMap)
            V₁.toCurve =
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap σ)
          ref₁.curveCell.symm := by
    apply Iso.ext
    simp only [θ, ref₁, baseChangeNodalChartRefinement, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
      Bicategory.whiskerLeftIso_hom]
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm)
  have hθ_pt : ∀ (U : Scheme.{u}) (t : U ⟶ S₀),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ ⟨op U⟩)).app
          (ULift.up (Discrete.mk t))).hom ≫
        (V₁.toCurve.app ⟨op U⟩).toFunctor.map
          (eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g))
            (show t ≫ c₁ = (t ≫ σ) ≫ ref₁.curveMap by
              rw [Category.assoc, hσ₁]))) := by
    intro U t
    have hμ : (μ₁.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk t)) =
        eqToHom (congrArg (fun g : U ⟶ V₁.curve => ULift.up (Discrete.mk g))
          (show t ≫ c₁ = (t ≫ σ) ≫ ref₁.curveMap by
            rw [Category.assoc, hσ₁])) :=
      Discrete.hom_eq
    simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    dsimp only [θ]
    rw [stApp_trans, stApp_trans, stApp_whiskerRight, stApp_assoc_hom, hμ]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  obtain ⟨hσ₂, hpaste₂⟩ := nodalSquareLine_overlap_sec_coh V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂
    ref₂ rfl HEq.rfl σ hσ₁ hσ_fam θ hθ_pt
  let μ₂ : Cell(schemeStack S₀, schemeStack V₂.curve;
      schemeStackMap c₂, (schemeStackMap σ).vcomp (schemeStackMap ref₂.curveMap)) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      ((congrArg schemeStackMap hσ₂.symm).trans (schemeStackMap_comp_eq σ ref₂.curveMap))
  exact nodalSquareLine_overlap_paste_eq sq hX hS hY hT D D' V₁ V₂ W S₀ v₀ c₁ c₂ e₁ e₂
    ref₁ ref₂ σ θ μ₁ μ₂ hpaste₁ hpaste₂

private theorem etalePullbackHomToOverHom_restrict_eq {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) {L M : Mod[Y]}
    {Z₀ U₁ U₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (f₁ : Z₀ ⟶ U₁) (f₂ : Z₀ ⟶ U₂)
    (ψ₁ : (P(E[U₁.v, hY, algebraicSpace_isDeligneMumford U₁.V])).obj L ⟶
      (P(E[U₁.v, hY, algebraicSpace_isDeligneMumford U₁.V])).obj M)
    (ψ₂ : (P(E[U₂.v, hY, algebraicSpace_isDeligneMumford U₂.V])).obj L ⟶
      (P(E[U₂.v, hY, algebraicSpace_isDeligneMumford U₂.V])).obj M)
    (h :
      let u₁ : StackInGroupoids.Hom (ofAlgSpace Z₀.V) (ofAlgSpace U₁.V) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap f₁.φ.hom
      let u₂ : StackInGroupoids.Hom (ofAlgSpace Z₀.V) (ofAlgSpace U₂.V) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap f₂.φ.hom
      let tri₁ := (etaleModuleCompIso U₁.v u₁ hY (algebraicSpace_isDeligneMumford U₁.V)
          (algebraicSpace_isDeligneMumford Z₀.V)).symm ≪≫
        etaleModuleTwoIso f₁.iso.symm hY (algebraicSpace_isDeligneMumford Z₀.V)
      let tri₂ := (etaleModuleCompIso U₂.v u₂ hY (algebraicSpace_isDeligneMumford U₂.V)
          (algebraicSpace_isDeligneMumford Z₀.V)).symm ≪≫
        etaleModuleTwoIso f₂.iso.symm hY (algebraicSpace_isDeligneMumford Z₀.V)
      tri₁.inv.app L ≫
          (P(E[u₁, algebraicSpace_isDeligneMumford U₁.V,
            algebraicSpace_isDeligneMumford Z₀.V])).map ψ₁ ≫
          tri₁.hom.app M =
        tri₂.inv.app L ≫
          (P(E[u₂, algebraicSpace_isDeligneMumford U₂.V,
            algebraicSpace_isDeligneMumford Z₀.V])).map ψ₂ ≫
          tri₂.hom.app M) :
    (L.val.linearHom M).obj.map f₁.op
        ((L.linearHomObjEquiv M U₁).symm (etalePullbackHomToOverHom hY U₁ ψ₁)) =
      (L.val.linearHom M).obj.map f₂.op
        ((L.linearHomObjEquiv M U₂).symm (etalePullbackHomToOverHom hY U₂ ψ₂)) :=
  (etalePullbackHomToOverHom_restrict hY f₁ ψ₁).trans
    ((congrArg (fun φ => (L.linearHomObjEquiv M Z₀).symm
      (etalePullbackHomToOverHom hY Z₀ φ)) h).trans
      (etalePullbackHomToOverHom_restrict hY f₂ ψ₂).symm)

private theorem nodalSquareLine_overlap_eq_ofAlgSpace
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V₁ V₂ : NodalSchemeChart p) (S₀ : Scheme.{u}) [IsAffine S₀]
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (c₁ : S₀ ⟶ V₁.curve) (c₂ : S₀ ⟶ V₂.curve)
    (u₁ : StackInGroupoids.Hom (schemeStack S₀) (schemeStack V₁.curve))
    (u₂ : StackInGroupoids.Hom (schemeStack S₀) (schemeStack V₂.curve))
    (hu₁ : u₁ = schemeStackMap c₁) (hu₂ : u₂ = schemeStackMap c₂)
    (e₁ : Cell(schemeStack S₀, Y; v₀, u₁.vcomp V₁.toCurve))
    (e₂ : Cell(schemeStack S₀, Y; v₀, u₂.vcomp V₂.toCurve)) :
    let L := (P(E[k, hX, hY])).obj D.data.line
    let M := D'.data.line
    let tri₁ := (etaleModuleCompIso V₁.toCurve u₁ hY DM[V₁.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₁.symm hY DM[S₀]
    let tri₂ := (etaleModuleCompIso V₂.toCurve u₂ hY DM[V₂.curve] DM[S₀]).symm ≪≫
      etaleModuleTwoIso e₂.symm hY DM[S₀]
    tri₁.inv.app L ≫
        (P(E[u₁, DM[V₁.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom ≫
        tri₁.hom.app M =
      tri₂.inv.app L ≫
        (P(E[u₂, DM[V₂.curve], DM[S₀]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom ≫
        tri₂.hom.app M := by
  subst u₁ u₂
  exact nodalSquareLine_overlap_eq_maps sq hX hS hY hT D D' V₁ V₂ S₀ v₀ c₁ c₂ e₁ e₂

section
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
private theorem nodalSquareLine_overlap_eq
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (V₁ V₂ : NodalSchemeChart p)
    (hv₁ : IsRepresentableWith (HoldsViaSome @Etale) V₁.toCurve)
    (hv₂ : IsRepresentableWith (HoldsViaSome @Etale) V₂.toCurve)
    (S₀ : Scheme.{u}) [IsAffine S₀]
    (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
    (hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀)
    (g₁ : (⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj V₁.curve, V₁.toCurve, hv₁⟩)
    (g₂ : (⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj V₂.curve, V₂.toCurve, hv₂⟩) :
    let L := (P(E[k, hX, hY])).obj D.data.line
    let M := D'.data.line
    (L.val.linearHom M).obj.map g₁.op
        ((L.linearHomObjEquiv M ⟨AlgSpace.ofScheme.obj V₁.curve, V₁.toCurve, hv₁⟩).symm
          (etalePullbackHomToOverHom hY ⟨AlgSpace.ofScheme.obj V₁.curve, V₁.toCurve, hv₁⟩
            (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom)) =
      (L.val.linearHom M).obj.map g₂.op
        ((L.linearHomObjEquiv M ⟨AlgSpace.ofScheme.obj V₂.curve, V₂.toCurve, hv₂⟩).symm
          (etalePullbackHomToOverHom hY ⟨AlgSpace.ofScheme.obj V₂.curve, V₂.toCurve, hv₂⟩
            (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom)) := by
  intro L M
  let c₁ : S₀ ⟶ V₁.curve := yoneda.preimage g₁.φ.hom
  let c₂ : S₀ ⟶ V₂.curve := yoneda.preimage g₂.φ.hom
  have hc₁ : yoneda.map c₁ = g₁.φ.hom := yoneda.map_preimage g₁.φ.hom
  have hc₂ : yoneda.map c₂ = g₂.φ.hom := yoneda.map_preimage g₂.φ.hom
  have hu₁ : (Pseudofunctor.ofPresheafMap g₁.φ.hom :
      StackInGroupoids.Hom (schemeStack S₀) (schemeStack V₁.curve)) = schemeStackMap c₁ := by
    rw [HodgeAtoms.schemeStackMap_def, hc₁]
  have hu₂ : (Pseudofunctor.ofPresheafMap g₂.φ.hom :
      StackInGroupoids.Hom (schemeStack S₀) (schemeStack V₂.curve)) = schemeStackMap c₂ := by
    rw [HodgeAtoms.schemeStackMap_def, hc₂]
  have h := nodalSquareLine_overlap_eq_ofAlgSpace sq hX hS hY hT D D' V₁ V₂ S₀ v₀ c₁ c₂
    _ _ hu₁ hu₂ g₁.iso g₂.iso

  exact etalePullbackHomToOverHom_restrict_eq hY (L := L) (M := M) g₁ g₂
    (nodalSquareLine_chartIso sq hX hS hY hT D D' V₁).hom
    (nodalSquareLine_chartIso sq hX hS hY hT D D' V₂).hom h
end

/-- Gluing the chart-level base-change line isomorphisms over an étale curve atlas of `Y`
produces a global line isomorphism agreeing with `nodalSquareLine_chartIso` on every
atlas chart. -/
theorem nodalSquareLine_glued_iso
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (hp : hasAffineNodalSchemeCharts p) :
    ∃ (A : Scheme.{u}) (aT : StackInGroupoids.Hom (schemeStack A) T)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) aT)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) aT)
      (V : A → NodalSchemeChart p) (r : ∀ x : A, (V x).base ⟶ A)
      (_ : ∀ x : A, Etale (r x))
      (_ : ∀ x : A, ∃ y : (V x).base, r x y = x)
      (_ : ∀ x : A, Nonempty (Cell(schemeStack (V x).base, T; (schemeStackMap (r x)).vcomp aT,
        (V x).toBase)))
      (b : (P(E[k, hX, hY])).obj D.data.line ≅ D'.data.line),
      ∀ x : A,
        (P(E[(V x).toCurve, hY, DM[(V x).curve]])).map b.hom =
          (nodalSquareLine_chartIso sq hX hS hY hT D D' (V x)).hom := by
  classical
  obtain ⟨A, aT, haEt, haSurj, V, r, -, hrEt, hry, hcell, -, hvCurve, hcov⟩ :=
    nodalChart_curve_atlas_cover hY hT hp
  let L : Mod[Y] := (P(E[k, hX, hY])).obj D.data.line
  let M : Mod[Y] := D'.data.line
  let U_Y : ULift.{u + 1} A → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    fun x => ⟨AlgSpace.ofScheme.obj (V x.down).curve, (V x.down).toCurve, hvCurve x.down⟩
  let mkOverIso : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L' M' : Mod[Y]}
      (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L' ≅
        (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M'),
      L'.over U ≅ M'.over U := fun U {L' M'} ψ =>
    { hom := etalePullbackHomToOverHom hY U ψ.hom
      inv := etalePullbackHomToOverHom hY U ψ.inv
      hom_inv_id := by
        rw [← etalePullbackHomToOverHom_comp, ψ.hom_inv_id, etalePullbackHomToOverHom_id]
      inv_hom_id := by
        rw [← etalePullbackHomToOverHom_comp, ψ.inv_hom_id, etalePullbackHomToOverHom_id] }
  let φ : ∀ x : ULift.{u + 1} A, L.over (U_Y x) ≅ M.over (U_Y x) :=
    fun x => mkOverIso (U_Y x) (nodalSquareLine_chartIso sq hX hS hY hT D D' (V x.down))
  have hcompat :
      (show Presheaf.FamilyOfElementsOnObjects (L.val.linearHom M).obj U_Y from
        fun x => (L.linearHomObjEquiv M (U_Y x)).symm (φ x).hom).IsCompatible := by
    intro Q i j fi fj
    let s_i := (L.linearHomObjEquiv M (U_Y i)).symm (φ i).hom
    let s_j := (L.linearHomObjEquiv M (U_Y j)).symm (φ j).hom
    let S_cov : Sieve Q :=
      { arrows := fun Z' q =>
          (L.val.linearHom M).obj.map (q ≫ fi).op s_i =
            (L.val.linearHom M).obj.map (q ≫ fj).op s_j
        downward_closed := fun {Z' Z''} q hq g => by
          have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
              (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s : (L.val.linearHom M).obj.obj (op C₁)),
              (L.val.linearHom M).obj.map (a₁ ≫ b₁).op s =
                (L.val.linearHom M).obj.map a₁.op ((L.val.linearHom M).obj.map b₁.op s) := by
            intro A₁ B₁ C₁ a₁ b₁ s
            rw [op_comp, CategoryTheory.Functor.map_comp]
            rfl
          rw [Category.assoc, Category.assoc, hcomp g (q ≫ fi), hcomp g (q ≫ fj), hq] }
    have hS_cov : S_cov ∈ etaleTopology Y.toSchPseudofunctor Q := by
      apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
      · intro Z' q _
        exact HodgeAtoms.Stack.etaleSiteHom_isEtale Y hY q
      · intro ptQ
        obtain ⟨UQ, aQ, haQ⟩ := Q.V.property.exists_etaleAtlas
        obtain ⟨uQ, huQ⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective aQ haQ ptQ
        let idx := UQ.affineCover.idx uQ
        let S₀ : Scheme.{u} := UQ.affineCover.X idx
        let ι : S₀ ⟶ UQ := UQ.affineCover.f idx
        haveI : IsAffine S₀ := inferInstance
        haveI : IsOpenImmersion ι := inferInstance
        have hι_et : Etale ι := inferInstance
        obtain ⟨s₀, hs₀⟩ := UQ.affineCover.covers uQ
        let φ₀ : yoneda.obj S₀ ⟶ Q.V.obj := yoneda.map ι ≫ aQ
        haveI : (MorphismProperty.presheaf (@Etale :
            MorphismProperty Scheme.{u})).IsStableUnderComposition :=
          MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)
        have hφ₀_et : MorphismProperty.presheaf @Etale φ₀ :=
          MorphismProperty.comp_mem (MorphismProperty.presheaf @Etale) (yoneda.map ι) aQ
            (MorphismProperty.relative_map (P := @Etale) (F := yoneda) hι_et) haQ.etale
        let v₀ : StackInGroupoids.Hom (schemeStack S₀) Y := (ofPresheafHom φ₀).vcomp Q.v
        have hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀ :=
          HodgeAtoms.Stack.compositionRepresentableEtale (ofPresheafHom φ₀) Q.v
            (HodgeAtoms.Stack.isRepresentableEtale_of_presheaf φ₀ hφ₀_et) Q.isEtale
        let Z₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩
        let q : Z₀ ⟶ Q := ⟨⟨φ₀⟩, @Iso.refl _ Pseudofunctor.StrongTrans.homCategory v₀⟩
        refine ⟨Z₀, q, ?_, schemePoint S₀ s₀, ?_⟩
        · exact nodalSquareLine_overlap_eq sq hX hS hY hT D D' (V i.down) (V j.down)
            (hvCurve i.down) (hvCurve j.down) S₀ v₀ hv₀ (q ≫ fi) (q ≫ fj)
        · change Points.map (yoneda.map ι ≫ aQ) (schemePoint S₀ s₀) = ptQ
          rw [pointsMap_comp, schemePoint_map, hs₀]
          exact huQ
    have hSep : Presieve.IsSeparatedFor (L.val.linearHom M).obj S_cov.arrows :=
      ((isSheaf_iff_isSheaf_of_type _ _).mp (L.val.linearHom M).property).isSeparated
        S_cov hS_cov
    apply hSep.ext
    intro Z' q hq
    have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s : (L.val.linearHom M).obj.obj (op C₁)),
        (L.val.linearHom M).obj.map a₁.op ((L.val.linearHom M).obj.map b₁.op s) =
          (L.val.linearHom M).obj.map (a₁ ≫ b₁).op s := by
      intro A₁ B₁ C₁ a₁ b₁ s
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    rw [hcomp q fi, hcomp q fj]
    exact hq
  obtain ⟨b, hb, -⟩ := determinantAtlasGluingOfCompatible
    (ringCatSheaf Oet[Y]) L M (ULift.{u + 1} A) U_Y hcov φ hcompat
  refine ⟨A, aT, haEt, haSurj, V, r, hrEt, hry, hcell, b, fun x => ?_⟩
  apply etalePullbackHomToOverHom_injective hY (U_Y (ULift.up x))
  exact (etalePullbackHomToOverHom_map hY (U_Y (ULift.up x)) b.hom).trans (hb (ULift.up x))

private theorem nodalSquareLine_any_chart_pullback
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (A : Scheme.{u}) (aT : StackInGroupoids.Hom (schemeStack A) T)
    (haEt : IsRepresentableWith (HoldsViaSome @Etale) aT)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) aT)
    (V_atlas : A → NodalSchemeChart p) (r : ∀ x : A, (V_atlas x).base ⟶ A)
    (hrEt : ∀ x : A, Etale (r x))
    (hry : ∀ x : A, ∃ y : (V_atlas x).base, r x y = x)
    (hcell : ∀ x : A, Nonempty (Cell(schemeStack (V_atlas x).base, T;
      (schemeStackMap (r x)).vcomp aT, (V_atlas x).toBase)))
    (b : (P(E[k, hX, hY])).obj D.data.line ≅ D'.data.line)
    (hb : ∀ x : A,
      (P(E[(V_atlas x).toCurve, hY, DM[(V_atlas x).curve]])).map b.hom =
        (nodalSquareLine_chartIso sq hX hS hY hT D D' (V_atlas x)).hom)
    (V : NodalSchemeChart p) :
    (P(E[V.toCurve, hY, DM[V.curve]])).map b.hom =
      (nodalSquareLine_chartIso sq hX hS hY hT D D' V).hom := by
  classical
  have hloc (s : V.base) :
      ∃ (S_s : Scheme.{u}) (_ : IsAffine S_s) (m_s : S_s ⟶ V.base),
        Etale m_s ∧ (∃ s' : S_s, m_s s' = s) ∧
        ∃ (x : A) (r_s : S_s ⟶ (V_atlas x).base),
          Nonempty (Cell(schemeStack S_s, T;
            (schemeStackMap r_s).vcomp (V_atlas x).toBase,
            (schemeStackMap m_s).vcomp V.toBase)) := by
    obtain ⟨W₀, w, u, -, hwEt, ⟨z, hz⟩, ⟨eW⟩⟩ :=
      HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas aT haEt haSurj V.toBase s
    let x : A := u z
    obtain ⟨y₀, hy₀⟩ := hry x
    obtain ⟨eU⟩ := hcell x
    haveI : Etale (r x) := hrEt x
    haveI : Etale w := hwEt
    let P : Scheme.{u} := pullback (r x) u
    obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ z hy₀
    let idx := P.affineCover.idx q
    let S_s : Scheme.{u} := P.affineCover.X idx
    let ι : S_s ⟶ P := P.affineCover.f idx
    haveI : IsAffine S_s := inferInstance
    haveI : IsOpenImmersion ι := inferInstance
    haveI : Etale ι := inferInstance
    haveI : Etale (pullback.snd (r x) u) := MorphismProperty.pullback_snd (r x) u (hrEt x)
    obtain ⟨q₀, hq₀⟩ := P.affineCover.covers q
    let m_s : S_s ⟶ V.base := ι ≫ pullback.snd (r x) u ≫ w
    let r_s : S_s ⟶ (V_atlas x).base := ι ≫ pullback.fst (r x) u
    have hm_et : Etale m_s := inferInstance
    have hms_hit : m_s q₀ = s := by
      change w (pullback.snd (r x) u (ι q₀)) = s
      rw [hq₀, hq₂, hz]
    have hcomm : r_s ≫ r x = (ι ≫ pullback.snd (r x) u) ≫ u := by
      simp only [r_s, Category.assoc, pullback.condition]
    let e₁ : Cell(schemeStack S_s, T;
        (schemeStackMap r_s).vcomp (V_atlas x).toBase,
        (schemeStackMap (r_s ≫ r x)).vcomp aT) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap r_s) eU.symm ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap r_s) (schemeStackMap (r x))
          aT).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            (schemeStackMap_comp_eq r_s (r x)).symm) aT
    let e₂ : Cell(schemeStack S_s, T;
        (schemeStackMap (r_s ≫ r x)).vcomp aT,
        (schemeStackMap (ι ≫ pullback.snd (r x) u)).vcomp ((schemeStackMap u).vcomp aT)) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            (by rw [hcomm, schemeStackMap_comp_eq]; rfl)) aT ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap (ι ≫ pullback.snd (r x) u))
          (schemeStackMap u) aT
    let e₃ : Cell(schemeStack S_s, T;
        (schemeStackMap (ι ≫ pullback.snd (r x) u)).vcomp ((schemeStackMap u).vcomp aT),
        (schemeStackMap m_s).vcomp V.toBase) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (schemeStackMap (ι ≫ pullback.snd (r x) u)) eW.symm ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap (ι ≫ pullback.snd (r x) u))
          (schemeStackMap w) V.toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            ((schemeStackMap_comp_eq (ι ≫ pullback.snd (r x) u) w).symm.trans
              (congrArg schemeStackMap (Category.assoc _ _ _)))) V.toBase
    exact ⟨S_s, inferInstance, m_s, hm_et, ⟨q₀, hms_hit⟩, x, r_s, ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩⟩
  let S_s : V.base → Scheme.{u} := fun s => (hloc s).choose
  haveI hAff_s (s : V.base) : IsAffine (S_s s) := (hloc s).choose_spec.choose
  let m_s (s : V.base) : S_s s ⟶ V.base := (hloc s).choose_spec.choose_spec.choose
  have hm_et (s : V.base) : Etale (m_s s) := (hloc s).choose_spec.choose_spec.choose_spec.1
  have hm_hit (s : V.base) : ∃ s' : S_s s, m_s s s' = s :=
    (hloc s).choose_spec.choose_spec.choose_spec.2.1
  let W_s (s : V.base) : NodalSchemeChart p := baseChangeNodalChart V (S_s s) (m_s s)
  let refV_s (s : V.base) : NodalChartRefinement V (W_s s) :=
    baseChangeNodalChartRefinement V (S_s s) (m_s s)
  let k_s (s : V.base) : (W_s s).curve ⟶ V.curve := (refV_s s).curveMap
  have hk_et (s : V.base) : Etale (k_s s) :=
    MorphismProperty.pullback_fst V.family (m_s s) (hm_et s)
  let vC (s : V.base) : StackInGroupoids.Hom (schemeStack (W_s s).curve) (schemeStack V.curve) :=
    schemeStackMap (k_s s)
  have hvC (s : V.base) : IsRepresentableWith (HoldsViaSome @Etale) (vC s) := by
    haveI : Etale (k_s s) := hk_et s
    exact HodgeAtoms.Stack.schemeStackMap_representableEtale (k_s s)
  have hjoint_C : ∀ (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) (schemeStack V.curve)) (x : U),
      ∃ (s : V.base) (R : SpaceRep (vC s) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint U x := by
    intro U t x
    let gU : U ⟶ V.curve := yoneda.preimage (homOfStrongTrans t)
    have hgU : yoneda.map gU = homOfStrongTrans t := yoneda.map_preimage _
    let c₀ : V.curve := gU x
    let s : V.base := V.family c₀
    obtain ⟨s', hs'⟩ := hm_hit s
    obtain ⟨w₀, hw₀₁, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := V.family) (g := m_s s)
        c₀ s' hs'.symm
    have hks_w₀ : k_s s w₀ = c₀ := hw₀₁
    obtain ⟨R, _⟩ := (hvC s).2.2 U t
    obtain ⟨q, -, hq₂⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := k_s s) (g := gU)
        w₀ x hks_w₀
    let P : Scheme.{u} := pullback (k_s s) gU
    let k₁ : P ⟶ (W_s s).curve := pullback.fst (k_s s) gU
    let l₁ : P ⟶ U := pullback.snd (k_s s) gU
    have he_t : Cell(schemeStack U, schemeStack V.curve; schemeStackMap gU, t) := by
      rw [HodgeAtoms.schemeStackMap_def, hgU]
      exact mapNatTransHomOfStrongTransIso t
    let θ₁ : ((vC s).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk k₁)) ≅
        ((schemeStackMap gU).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l₁)) :=
      eqToIso (by
        dsimp only [vC]
        change ((schemeStackMap (k_s s)).app ⟨op P⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (W_s s).curve) (op P)).symm k₁) =
          ((schemeStackMap gU).app ⟨op P⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op P)).symm l₁)
        have h1 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := op P) (k_s s) k₁
        have h2 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := op P) gU l₁
        have hc : k₁ ≫ k_s s = l₁ ≫ gU := by
          simpa only [k₁, l₁] using pullback.condition
        exact h1.trans ((congrArg (fun h : P ⟶ V.curve =>
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V.curve) (op P)).symm h) hc).trans
            h2.symm))
    let θ₂ : ((schemeStackMap gU).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l₁)) ≅
        (t.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l₁)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he_t ⟨op P⟩)).app
        (ULift.up (Discrete.mk l₁))
    obtain ⟨mP, -, hmPBase⟩ := R.exists_map_of_iso k₁ l₁ (θ₁ ≪≫ θ₂)
    refine ⟨s, R, Points.map mP (schemePoint P q), ?_⟩
    rw [← pointsMap_comp, hmPBase, schemePoint_map]
    change schemePoint U (pullback.snd (k_s s) gU q) = schemePoint U x
    rw [hq₂]
  let Pmap (s : V.base) :=
    modulePullback.{u + 1} (Oet[schemeStack V.curve]) (Oet[schemeStack (W_s s).curve])
      E[vC s, DM[V.curve], DM[(W_s s).curve]]
  have hexact (s : V.base) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (vC s) DM[V.curve]
      DM[(W_s s).curve] (hvC s)
  have instLim (s : V.base) : PreservesFiniteLimits (Pmap s) := (hexact s).1
  have instColim (s : V.base) : PreservesFiniteColimits (Pmap s) := (hexact s).2.1
  have hReflect : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms (schemeStack V.curve) V.base
      DM[V.curve] (fun s => (W_s s).curve) vC hvC hjoint_C
      (fun s => DM[(W_s s).curve]) instLim instColim
  have instPar (s : V.base) : PreservesLimitsOfShape WalkingParallelPair (Pmap s) :=
    (instLim s).preservesFiniteLimits WalkingParallelPair
  have hFaithful : JointlyFaithful Pmap :=
    @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ Pmap hReflect instPar _
  apply hFaithful.map_injective
  intro s
  obtain ⟨x, r_s, ⟨β_s⟩⟩ := (hloc s).choose_spec.choose_spec.choose_spec.2.2
  obtain ⟨kx, sqx, cCellx, hcohx⟩ :=
    exists_nodalChartRefinement_of_baseMap (V_atlas x) (W_s s) r_s β_s
  let refx : NodalChartRefinement (V_atlas x) (W_s s) := ⟨r_s, kx, sqx, β_s, cCellx, hcohx⟩
  let L : Mod[Y] := (P(E[k, hX, hY])).obj D.data.line
  let M : Mod[Y] := D'.data.line
  let triV := (etaleModuleCompIso V.toCurve (vC s) hY DM[V.curve] DM[(W_s s).curve]).symm ≪≫
    etaleModuleTwoIso (refV_s s).curveCell hY DM[(W_s s).curve]
  let trix := (etaleModuleCompIso (V_atlas x).toCurve (schemeStackMap refx.curveMap) hY
      DM[(V_atlas x).curve] DM[(W_s s).curve]).symm ≪≫
    etaleModuleTwoIso refx.curveCell hY DM[(W_s s).curve]
  have hcompatV :
      triV.inv.app L ≫ (Pmap s).map (nodalSquareLine_chartIso sq hX hS hY hT D D' V).hom ≫
        triV.hom.app M =
      (nodalSquareLine_chartIso sq hX hS hY hT D D' (W_s s)).hom := by
    rw [nodalSquareLine_chartIso_hom, nodalSquareLine_chartIso_hom]
    exact nodalSquareLine_refinement_compat sq hX hS hY hT D D' (refV_s s)
      (nodalPastedOuterSquare sq V).choose (nodalPastedOuterSquare sq (W_s s)).choose
      (nodalPastedOuterSquare sq V).choose_spec (nodalPastedOuterSquare sq (W_s s)).choose_spec
  have hcompatx :
      trix.inv.app L ≫
        (P(E[schemeStackMap refx.curveMap, DM[(V_atlas x).curve], DM[(W_s s).curve]])).map
          (nodalSquareLine_chartIso sq hX hS hY hT D D' (V_atlas x)).hom ≫
        trix.hom.app M =
      (nodalSquareLine_chartIso sq hX hS hY hT D D' (W_s s)).hom := by
    rw [nodalSquareLine_chartIso_hom, nodalSquareLine_chartIso_hom]
    exact nodalSquareLine_refinement_compat sq hX hS hY hT D D' refx
      (nodalPastedOuterSquare sq (V_atlas x)).choose (nodalPastedOuterSquare sq (W_s s)).choose
      (nodalPastedOuterSquare sq (V_atlas x)).choose_spec
      (nodalPastedOuterSquare sq (W_s s)).choose_spec
  have hnatV :
      triV.inv.app L ≫ (Pmap s).map ((P(E[V.toCurve, hY, DM[V.curve]])).map b.hom) ≫
        triV.hom.app M =
      (P(E[(W_s s).toCurve, hY, DM[(W_s s).curve]])).map b.hom := by
    have hnat := triV.hom.naturality b.hom
    change (Pmap s).map ((P(E[V.toCurve, hY, DM[V.curve]])).map b.hom) ≫ triV.hom.app M =
      triV.hom.app L ≫ (P(E[(W_s s).toCurve, hY, DM[(W_s s).curve]])).map b.hom at hnat
    rw [hnat, Iso.inv_hom_id_app_assoc]
  have hnatx :
      trix.inv.app L ≫
        (P(E[schemeStackMap refx.curveMap, DM[(V_atlas x).curve], DM[(W_s s).curve]])).map
          ((P(E[(V_atlas x).toCurve, hY, DM[(V_atlas x).curve]])).map b.hom) ≫
        trix.hom.app M =
      (P(E[(W_s s).toCurve, hY, DM[(W_s s).curve]])).map b.hom := by
    have hnat := trix.hom.naturality b.hom
    change (P(E[schemeStackMap refx.curveMap, DM[(V_atlas x).curve], DM[(W_s s).curve]])).map
          ((P(E[(V_atlas x).toCurve, hY, DM[(V_atlas x).curve]])).map b.hom) ≫ trix.hom.app M =
      trix.hom.app L ≫ (P(E[(W_s s).toCurve, hY, DM[(W_s s).curve]])).map b.hom at hnat
    rw [hnat, Iso.inv_hom_id_app_assoc]
  have hconj :
      triV.inv.app L ≫ (Pmap s).map ((P(E[V.toCurve, hY, DM[V.curve]])).map b.hom) ≫
        triV.hom.app M =
      triV.inv.app L ≫ (Pmap s).map (nodalSquareLine_chartIso sq hX hS hY hT D D' V).hom ≫
        triV.hom.app M := by
    rw [hnatV, ← hnatx, hb x, hcompatx, hcompatV]
  exact (cancel_mono (triV.hom.app M)).mp ((cancel_epi (triV.inv.app L)).mp hconj)

/-- The glued line isomorphism satisfies `lineBaseChangeOnChart` on every target nodal scheme
chart `V` and every outer 2-Cartesian square `outer`. -/
theorem nodalSquareLine_any_chart
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}}
    (D : NodalTraceDescent f hX hS tr) (D' : NodalTraceDescent p hY hT tr)
    (A : Scheme.{u}) (aT : StackInGroupoids.Hom (schemeStack A) T)
    (haEt : IsRepresentableWith (HoldsViaSome @Etale) aT)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) aT)
    (V_atlas : A → NodalSchemeChart p) (r : ∀ x : A, (V_atlas x).base ⟶ A)
    (hrEt : ∀ x : A, Etale (r x))
    (hry : ∀ x : A, ∃ y : (V_atlas x).base, r x y = x)
    (hcell : ∀ x : A, Nonempty (Cell(schemeStack (V_atlas x).base, T;
      (schemeStackMap (r x)).vcomp aT, (V_atlas x).toBase)))
    (b : (P(E[k, hX, hY])).obj D.data.line ≅ D'.data.line)
    (hb : ∀ x : A,
      (P(E[(V_atlas x).toCurve, hY, DM[(V_atlas x).curve]])).map b.hom =
        (nodalSquareLine_chartIso sq hX hS hY hT D D' (V_atlas x)).hom)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]) :
    D.lineBaseChangeOnChart D' sq b V outer := by
  rw [NodalTraceDescent.lineBaseChangeOnChart_iff]
  intro houter
  have hother := nodalSquareLine_other_outer sq D V
    (nodalPastedOuterSquare sq V).choose outer
    (nodalPastedOuterSquare sq V).choose_spec houter
  rw [hother]
  have hpb := nodalSquareLine_any_chart_pullback sq hX hS hY hT D D'
    A aT haEt haSurj V_atlas r hrEt hry hcell b hb V
  rw [hpb, nodalSquareLine_chartIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
