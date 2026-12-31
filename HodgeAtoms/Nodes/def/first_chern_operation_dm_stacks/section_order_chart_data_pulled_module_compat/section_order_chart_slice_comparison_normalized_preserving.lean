module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

universe w v z s

/-- Cancellation of three functor transports: applying the inverse of a
functor-transported isomorphism and then the composite isomorphism is the
second isomorphism alone, on sections. -/
private theorem cancelSections3 {A : Type z} [Category.{s} A]
    {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]
    {R : Aᵒᵖ ⥤ RingCat.{w}}
    (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ PresheafOfModules.{v} R)
    {X Y Z : C} (i : X ≅ Y) (j : Y ≅ Z)
    (O : Aᵒᵖ) (x : (H.obj (G.obj (F.obj Y))).obj O) :
    HEq ((H.mapIso (G.mapIso (F.mapIso (i ≪≫ j)))).hom.app O
      ((H.mapIso (G.mapIso (F.mapIso i.symm))).hom.app O x))
      ((H.mapIso (G.mapIso (F.mapIso j))).hom.app O x) := by
  let K := F ⋙ G ⋙ H
  have he : (K.mapIso i.symm).hom ≫ (K.mapIso (i ≪≫ j)).hom = (K.mapIso j).hom := by
    simp only [Functor.mapIso_hom, Iso.symm_hom, Iso.trans_hom, ← K.map_comp,
      Iso.inv_hom_id_assoc]
  exact heq_of_eq (congrArg (fun θ : K.obj Y ⟶ K.obj Z => θ.app O x) he)

/-- A normalized slice comparison preserves the pullback-unit evaluation on every
common chart open: undoing the étale-pullback comparison and applying the comparison
built from a normalized functor isomorphism sends the pulled section over the open
to the original section. -/
@[blueprint "section_order_chart_slice_comparison_normalized_preserving"]
theorem sectionOrderChartSliceComparison_normalized_preserving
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
        HEq (((SheafOfModules.forget (U.ringCatSheaf)).mapIso
          ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
            ((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack U)).inv).mapIso
              (HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p ≪≫
                Φ.app ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M))))).hom.app (op O)
          (((SheafOfModules.forget (U.ringCatSheaf)).mapIso
            ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison (schemeStack U)).inv).mapIso
                (HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p).symm))).hom.app
            (op O)
            ((rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
              hPullDense r).2.1 (op ⟨V, hPulledMem⟩))))
          (r.2.1 (op ⟨V', hOriginalMem⟩)) := by
  intro Z Φ hΦ r fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem q V V'
  refine HEq.trans (cancelSections3 _ _ _ _ _ _ _) ?_
  exact (sectionOrderChartSliceComparison_normalized_preserving_etale hX hU p hp M Φ hΦ r
    fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem).choose_spec.choose_spec.2.2

end HodgeAtoms.Stack.IntegralSubstack
