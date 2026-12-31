module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.comp_mk
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.representative_compare
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.unit_underlying_heq
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.of_pointwise
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_section_pair_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackChartSectionTranspose
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_local_lifting
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat_aux
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



/-- The étale section pullback agrees with evaluating the adjunction unit at the section pair. -/
theorem etaleSectionPullback_heq_eval {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W)) (x : M'.val.obj (op V)) :
    HEq (etaleSectionPullback g hX hX' M' V W s x)
      (etaleEval g hX hX'
        ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app M') V W s x) :=
  heq_of_eq (etaleSectionPullback_eq_eval g hX hX' M' V W s x)

/-- The module adjunction unit at a module, typed as a map to the direct image of the pullback. -/
noncomputable def adjUnit_app_typed {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    M' ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj M') :=
  (Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _
    (inducedEtaleRingedToposMorphism g hX hX')).unit.app M'

/-- Forgetting a map equal to the module adjunction unit: the underlying unit on types is
heterogeneously equal to the forgotten map. Stated with the map as a typed binder so that
instantiating it at a concrete morphism never compares two spellings of the unit's codomain. -/
theorem modulePullbackUnitOnTypes_heq_forgetMap
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    (η : M ⟶ (Sheaf.moduleDirectImage φ).obj ((Sheaf.modulePullback R S φ).obj M))
    (hη : η = (Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M) :
    HEq (Sheaf.modulePullbackUnitOnTypes φ M)
      ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map η) := by
  subst hη
  exact CategoryTheory.Sheaf.modulePullbackUnitOnTypes_heq_forgetUnit φ M

/-- The pullback unit on types is heterogeneously equal to the underlying map of the typed
adjunction unit. -/
theorem unitOnTypes_heq_adjUnit_map {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    HEq (Sheaf.modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism g hX hX') M')
      ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).map (adjUnit_app_typed hX hX' g M')) :=
  modulePullbackUnitOnTypes_heq_forgetMap (inducedEtaleRingedToposMorphism g hX hX') M'
    (adjUnit_app_typed hX hX' g M') rfl

/-- Evaluating the adjunction unit at a section pair agrees heterogeneously with evaluating the
pullback unit on types. -/
theorem eval_heq_unitEval_adjUnit {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W)) (x : M'.val.obj (op V)) :
    HEq (etaleEval g hX hX' ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hX hX')).unit.app M') V W s x)
      (((Sheaf.modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism g hX hX') M').hom.app (op V) x).hom.app (op W) s) :=
  unitEval_heq_of_underlying g hX hX' M'
    ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj M')
    (adjUnit_app_typed hX hX' g M')
    (Sheaf.modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism g hX hX') M')
    (unitOnTypes_heq_adjUnit_map hX hX' g M') V W s x

/-- The étale section pullback of a section agrees heterogeneously with evaluating the pullback
unit on types at the section pair. -/
theorem etaleSectionPullback_heq_unitEval {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W)) (x : M'.val.obj (op V)) :
    HEq (etaleSectionPullback g hX hX' M' V W s x)
      ((((Sheaf.modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism g hX hX') M').hom.app
          (op V)) x).hom.app (op W) s) :=
  (etaleSectionPullback_heq_eval hX hX' g M' V W s x).trans
    (eval_heq_unitEval_adjUnit hX hX' g M' V W s x)

/-- Restricting a representative's section along a morphism of étale objects is heterogeneously
the section at the smaller object, in the underlying sheaf of types. -/
theorem representative_map_heq {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (R : rationalSectionRepresentative X M)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hV : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1)
    (hW : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈ R.1.1)
    (f : W ⟶ V) :
    HEq (((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M)).obj.map f.op
        (R.2.1 (op ⟨V, hV⟩)))
      (R.2.1 (op ⟨W, hW⟩)) := by
  have hres := R.2.2 (j := op ⟨V, hV⟩) (j' := op ⟨W, hW⟩) (f := Opposite.op (⟨f⟩ : (⟨W, hW⟩ : ObjectProperty.FullSubcategory (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor => ∀ (T : Scheme.{u}) (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T), dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1)) ⟶ (⟨V, hV⟩ : ObjectProperty.FullSubcategory (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor => ∀ (T : Scheme.{u}) (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T), dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1))))
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.op_map,
    ObjectProperty.ι_map] at hres
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.sheafCompose_obj_obj,
    CategoryTheory.Functor.comp_map]
  exact hres.heq

/-- Restricting a transported representative section along a morphism of étale objects is
heterogeneously the transported section at the smaller object. -/
theorem representative_map_iso_heq {X : StackInGroupoids.{u}}
    {M N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    (R : rationalSectionRepresentative X M) (ι : M ≅ N)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hV : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1)
    (hW : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈ R.1.1)
    (f : W ⟶ V) :
    HEq (((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj N)).obj.map f.op
        ((ι.hom.val.app (op V)).hom (R.2.1 (op ⟨V, hV⟩))))
      ((ι.hom.val.app (op W)).hom (R.2.1 (op ⟨W, hW⟩))) := by
  have hres := R.2.2 (j := op ⟨V, hV⟩) (j' := op ⟨W, hW⟩) (f := Opposite.op (⟨f⟩ : (⟨W, hW⟩ : ObjectProperty.FullSubcategory (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor => ∀ (T : Scheme.{u}) (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T), dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1)) ⟶ (⟨V, hV⟩ : ObjectProperty.FullSubcategory (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor => ∀ (T : Scheme.{u}) (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T), dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ R.1.1))))
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.op_map,
    ObjectProperty.ι_map] at hres
  have hnat := ConcreteCategory.congr_hom (ι.hom.val.naturality f.op) (R.2.1 (op ⟨V, hV⟩))
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.sheafCompose_obj_obj,
    CategoryTheory.Functor.comp_map]
  exact (hnat.symm.trans (congrArg ((ι.hom.val.app (op W)).hom) hres)).heq

/-- The iterated étale section pullback along `g` of a representative's section is
heterogeneously equal to the pulled representative's section. -/
theorem etaleSectionPullback_pullback_heq {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X M)
    (fPts : dmFiniteTypeProperStacks.points X' → dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X')
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X') (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X' T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t g) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X') (fPts ⁻¹' A))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hX').obj (op W))
    (hOrig : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ r.1.1)
    (hPull : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X' T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈
          (rationalSectionRepresentative.pullback g hX' hX M fPts hfPts hfPtsEq
            hPullDense r).1.1) :
    HEq (etaleSectionPullback g hX hX'
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M) V W s
        (r.2.1 (op ⟨V, hOrig⟩)))
      ((rationalSectionRepresentative.pullback g hX' hX M fPts hfPts hfPtsEq
        hPullDense r).2.1 (op ⟨W, hPull⟩)) :=
  (etaleSectionPullback_heq_unitEval hX hX' g
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M) V W s
    (r.2.1 (op ⟨V, hOrig⟩))).trans
    (pulledSection_unit_eval hX hX' g M r fPts hfPts hfPtsEq hPullDense V W s hOrig hPull)

end HodgeAtoms.Stack
