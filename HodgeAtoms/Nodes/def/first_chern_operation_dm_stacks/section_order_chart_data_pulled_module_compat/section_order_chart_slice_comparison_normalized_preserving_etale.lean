module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleStructureMapChart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.global_coproduct_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.geometric_unit_yoneda_section_eval
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.unit_map_api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.etale_module_unit_section_eval
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.etale_module_mate_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_map_val_app.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction_site

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

private theorem sectionPair_agree {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (f : ((sliceChartFunctor hX Z).obj V).left ⟶ V') :
    let s : ((sectionPairFunctor Z.v hX (algebraicSpace_isDeligneMumford Z.V)).obj V').obj.obj
      (op V) := ⟨f.φ, f.iso.symm⟩
    s.1 = f.φ ∧ ∀ (Q : Scheme.{u}ᵒᵖ) (z : V.V.obj.obj Q),
      HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
        (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom) := by
  intro s
  refine ⟨rfl, ?_⟩
  intro Q z
  have hα : (f.α Q z).hom =
      (f.iso.hom.as.app ⟨Q⟩).toNatTrans.app (ULift.up (Discrete.mk z)) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk z)))
      (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨Q⟩)
  have e : s.2.symm = f.iso := Iso.ext rfl
  rw [e, hα]
  exact heq_of_eq (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk z)))
    (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨Q⟩))

/-- An equality of chart objects supplies a matching section pair, with trivial
transport on the values of every module. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale.0.HodgeAtoms.Stack.IntegralSubstack.chartWitness"]
theorem chartWitness {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (h : ((sliceChartFunctor hX Z).obj V).left = V') :
    ∃ f : ((sliceChartFunctor hX Z).obj V).left ⟶ V',
      ∃ s : ((sectionPairFunctor Z.v hX (algebraicSpace_isDeligneMumford Z.V)).obj V').obj.obj
          (op V),
        s.1 = f.φ ∧
        (∀ (Q : Scheme.{u}ᵒᵖ) (z : V.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
        ∀ (N : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (x : N.val.obj (op V')), HEq (N.val.map f.op x) x := by
  let f : ((sliceChartFunctor hX Z).obj V).left ⟶ V' := eqToHom h
  let s : ((sectionPairFunctor Z.v hX (algebraicSpace_isDeligneMumford Z.V)).obj V').obj.obj
      (op V) := ⟨f.φ, f.iso.symm⟩
  have ha := sectionPair_agree hX Z V V' f
  refine ⟨f, s, ha.1, ha.2, ?_⟩
  intro N x
  change HEq ((N.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}).map (eqToHom h).op x) x
  exact Stacks.AlgebraicGeometry.Stack.map_eqToHom_heq
    (F := N.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) h x

private theorem zariskiTransport_gen {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    ∀ (pull res : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
      (Φapp : pull ≅ res) (O : U.Opens),
      let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
      let V := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale O
      ∀ x : ((SheafOfModules.forget.{u + 1} (U.ringCatSheaf)).obj
          ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison (schemeStack U)).inv).obj pull))).obj (op O),
        (((SheafOfModules.forget.{u + 1} (U.ringCatSheaf)).mapIso
            ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison (schemeStack U)).inv).mapIso
                Φapp))).hom.app (op O)) x =
          ((Φapp.hom.val.app (op V)) x) := by
  intro Z pull res Φapp O q V x
  simp only [Functor.mapIso_hom, SheafOfModules.forget_map]
  show ((((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).map
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).inv).map
        Φapp.hom)).val.app (op O)) x) = ((Φapp.hom.val.app (op V)) x)
  have h2 := HodgeAtoms.Stack.zariskiRestriction_map_val_app
    (schemeStack U).toSchPseudofunctor U q.v q.isEtale
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).inv).map
      Φapp.hom) (op O) x
  rw [h2]
  rfl

/-- Evaluating the pullback unit at a section pair recovers the pulled representative
on every object lying in its domain above an object in the original domain. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale.0.HodgeAtoms.Stack.IntegralSubstack.pulledSection_unit_eval"]
theorem pulledSection_unit_eval
    {X X' : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X M)
    (fPts : dmFiniteTypeProperStacks.points X' → dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X')
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X') (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X' T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp t g) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X') (fPts ⁻¹' A))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (hOrig : ∀ (T : Scheme.{u}) (a : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ r.1.1)
    (hPull : ∀ (T : Scheme.{u}) (a : AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X' T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈
          (rationalSectionRepresentative.pullback g hX' hX M fPts hfPts hfPtsEq hPullDense r).1.1) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing X'.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let M' := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let x := r.2.1 (op ⟨V, hOrig⟩)
    let unitSection := (((Sheaf.modulePullbackUnitOnTypes η M').hom.app (op V) x).hom.app (op W) s)
    HEq unitSection
      ((rationalSectionRepresentative.pullback g hX' hX M fPts hfPts hfPtsEq hPullDense r).2.1
        (op ⟨W, hPull⟩)) := by
  intro R T η M' U x unitSection
  have hpre : ∀ (T : Scheme.{u}) (a : AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X' T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈
          fPts ⁻¹' r.1.1 := by
    simpa only [rationalSectionRepresentative.pullback_domain g hX' hX M fPts hfPts hfPtsEq
      hPullDense r] using hPull
  let z : (denseOpenSubterminal X r.1.1).obj (op V) := ⟨⟨hOrig⟩⟩
  let pt := HodgeAtoms.dmSectionPairPoint g hX hX' s
  let σ := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
    (yonedaEquiv.symm z)
  let v := (η.geometric.L.map σ).hom.app (op W) pt
  have hv : (Classical.choice (inverseImage_denseOpenSubterminal_unique g hX' hX fPts hfPtsEq
      r.1.1 r.1.2.1 W hpre)).default = v := by
    letI := Classical.choice (inverseImage_denseOpenSubterminal_unique g hX' hX fPts hfPtsEq
      r.1.1 r.1.2.1 W hpre)
    exact Subsingleton.elim _ _
  have hsection := rationalSectionRepresentative.pullback_section_apply g hX' hX M fPts hfPts
    hfPtsEq hPullDense r W hpre hPull
  have hyoneda := rationalSectionRepresentative.toSheafHom_yoneda hX M r V z
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _)
      (Sheaf.modulePullbackRingMap η).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
        (Sheaf.modulePullbackRingMap η).hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := etaleTopology X'.toSchPseudofunctor)
    (K := etaleTopology X'.toSchPseudofunctor) (Sheaf.modulePullbackRingMap η)).isRightAdjoint
  have hgeom : HEq unitSection
      ((rationalSectionPullbackUnit g hX' hX M).app (op W)
        ((η.geometric.L.map (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm x))).hom.app (op W) pt)) := by
    let q := (η.geometric.L.map (((sheafificationAdjunction
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv _ (U.obj M')).symm
        (yonedaEquiv.symm x))).hom.app (op W) pt
    have hg := etaleModuleUnit_section_eval hX hX' g M' V W s x
    have hu := rationalSectionPullbackUnit_underlyingSection g hX' hX M W q
    exact hg.trans hu
  have hfunctor : ((η.geometric.L.map (rationalSectionRepresentative.toSheafHom hX M r)).hom.app
      (op W) v) =
      ((η.geometric.L.map (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
        (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm x))).hom.app (op W) pt) := by
    have hh := congrArg (fun k => (η.geometric.L.map k).hom.app (op W) pt) hyoneda
    simp only [Functor.map_comp, NatTrans.comp_app, types_comp_apply] at hh
    exact hh
  rw [hv] at hsection
  simp only [NatTrans.comp_app, types_comp_apply] at hsection
  have hf := congrArg (fun q => (rationalSectionPullbackUnit g hX' hX M).app (op W) q) hfunctor
  exact hgeom.trans (heq_of_eq (hf.symm.trans hsection.symm))

attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction Sheaf.modulePullback

/-- Etale-level step of the normalized preserving proof: for the Zariski object of an
open `O` over `X` and the identity-chart Zariski object of `O`, there is a slice-chart
arrow and an agreeing section pair, the normalized comparison sends the pulled section
over the identity-chart object to the restriction of the original section along that
arrow, and that restriction is heterogeneously the original section. -/
@[blueprint "section_order_chart_slice_comparison_normalized_preserving_etale"]
theorem sectionOrderChartSliceComparison_normalized_preserving_etale
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    ∀ (Φ : Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)) ≅
      SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z ⋙
        normalChartSliceModules hX Z),
      normalChartModulePullbackComparison hX Z Φ →
      ∀ (r : rationalSectionRepresentative X M)
      (fPts : dmFiniteTypeProperStacks.points (schemeStack U) →
        dmFiniteTypeProperStacks.points X)
      (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
        (dmFiniteTypeProperStacks.pointsTopology X) fPts)
      (hfPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U)) (x : T),
        fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T t x) =
          dmFiniteTypeProperStacks.pointOfScheme X T
            (Pseudofunctor.StrongTrans.vcomp t p) x)
      (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U)) (fPts ⁻¹' A)),
      ∀ (O : U.Opens)
        (hOriginalMem :
          let V := zariskiRestrictionObj X.toSchPseudofunctor U p hp O
          ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
            dmFiniteTypeProperStacks.pointOfScheme X T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈ r.1.1)
        (hPulledMem :
          let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
          let V := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale O
          ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
            dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈
              (rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
                hPullDense r).1.1),
        let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
        let V := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale O
        let V' := zariskiRestrictionObj X.toSchPseudofunctor U p hp O
        let M' : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
          (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M
        ∃ f : ((sliceChartFunctor hX Z).obj V).left ⟶ V',
          ∃ s : ((sectionPairFunctor Z.v hX (algebraicSpace_isDeligneMumford Z.V)).obj V').obj.obj
              (op V),
            s.1 = EtaleSiteHom.φ f ∧
            (∀ (Q : Scheme.{u}ᵒᵖ) (z : V.V.obj.obj Q),
              HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
                (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
            HEq (((SheafOfModules.forget.{u + 1} (U.ringCatSheaf)).mapIso
                ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
                  ((SheafOfModules.restrictScalars.{u + 1}
                    (structureSheafComparison (schemeStack U)).inv).mapIso
                    (Φ.app M')))).hom.app (op O)
              ((rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
                hPullDense r).2.1 (op ⟨V, hPulledMem⟩)))
              (r.2.1 (op ⟨V', hOriginalMem⟩)) := by
  intro Z Φ hΦ r fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem q V V' M'
  obtain ⟨fA, hsA, h1, h2, hRestrict⟩ :=
    chartWitness hX Z V V'
      (congrArg (fun G => G.obj O) (HodgeAtoms.Stack.etaleChartIdentitySite hX p hp))
  refine ⟨fA, hsA, h1, h2, ?_⟩
  refine HEq.trans ?_ (hRestrict M' (r.2.1 (op ⟨V', hOriginalMem⟩)))
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Y := ofAlgSpace Z.V
  let T := structureSheafCommRing Y.toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
  let res := SheafOfModules.overFunctor.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) Z ⋙
    normalChartSliceModules hX Z
  let UT := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  let adj := Sheaf.modulePullbackDirectImageAdjunction R T η
  let x := r.2.1 (op ⟨V', hOriginalMem⟩)
  let mate := adj.homEquiv M' (res.obj M') (Φ.hom.app M')
  let onTypes := Sheaf.modulePullbackMateOnTypes η M' (res.obj M') (Φ.hom.app M')
  have hnorm : (onTypes.hom.app (op V') x).hom.app (op V) hsA = M'.val.map fA.op x := by
    exact normalChartModulePullbackComparison_normalized_eval hX Z Φ hΦ M' V' V fA x hsA h1 h2
  refine HEq.trans ?_ (heq_of_eq hnorm)
  let pulled := (rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
    hPullDense r).2.1 (op ⟨V, hPulledMem⟩)
  let unit := (((Sheaf.modulePullbackUnitOnTypes η M').hom.app (op V') x).hom.app (op V) hsA)
  have hr : HEq unit pulled := by
    exact pulledSection_unit_eval hX hU p M r fPts hfPts hfPtsEq hPullDense V' V hsA
      hOriginalMem hPulledMem
  have hm := etaleModuleMate_section Z.v hX (algebraicSpace_isDeligneMumford Z.V)
    M' (res.obj M') (Φ.hom.app M') V' V x hsA
  have hz := zariskiTransport_gen hX hU p hp _ _ (Φ.app M') O pulled
  have hu : HEq (((Φ.hom.app M').val.app (op V)) unit)
      (((Φ.hom.app M').val.app (op V)) pulled) := by
    exact heq_of_eq (congrArg ((Φ.hom.app M').val.app (op V)).hom (eq_of_heq hr))
  exact (heq_of_eq hz).trans (hu.symm.trans (heq_of_eq hm.symm))

end HodgeAtoms.Stack.IntegralSubstack
