module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projection_adjunct.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projection_conormal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_restrict.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public section
open CategoryTheory CategoryTheory.Sheaf Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Projection of square-zero extensions supplies both the conormal
boundary square and the coefficient adjunction for its pushout. -/
theorem traceKernel_projection_data
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B R : Sheaf J CommRingCat.{u+1}} (a : A ⟶ B) (β : B ⟶ R)
    {M : SheafOfModules.{u+1} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (P : AlgebraExtension (a ≫ β) M)
    (Q : AlgebraExtension a ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map β)).obj M))
    (h : Q.extension ⟶ P.extension)
    (hinc : ∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (Q.incl (U := U) m) = P.incl m)
    (ha : Q.algebraMap ≫ h = P.algebraMap) (hr : h ≫ P.reduction = Q.reduction ≫ β)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap Q.reduction)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing Q.reduction))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap P.reduction)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing P.reduction))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation Q.reduction e) (he' : isCotangentConormalTruncation P.reduction e')
    (θ' : cotangentKernelInQuotientRing P.reduction ⟶ M)
    (ht' : ∀ (V : C) (s : (cotangentKernelInSourceRing P.reduction).val.obj (op V)),
      P.incl (U := op V) (θ'.val.app (op V) (cotangentKernelSectionClass P.reduction s)) =
        cotangentKernelSectionValue P.reduction s) :
    let f := ringedToposMorphismOfRingMap β
    let g := Q.algebraMap
    let r := Q.reduction
    let q := P.reduction
    let b := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ P.algebraMap
    ∃ hc : (ringedInverseImage f.geometric).map (g ≫ r) ≫ f.structureMap = b ≫ q,
    let H := RingedToposMorphism.id B
    let η := RingedToposMorphism.Iso.refl H
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose_spec.2
    let l := RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J
    let p := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g
    let k := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap (g ≫ r))
    let t := (totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison B).app k
    ∃ hp : (ringedInverseImage H.geometric).map (g ≫ r) ≫ H.structureMap = p ≫ r,
      l.inv.app A ≫ p = g ∧
      ∃ c : (modulePullback B R f).obj (cotangentKernelInQuotientRing r) ⟶
        cotangentKernelInQuotientRing q,
        ringedToposCotangentMap (g ≫ r) q f _ hc ≫ conormalTruncationMap e' =
          (ringedToposTotalLeftPullback B R f).map
            (t.inv ≫ ringedToposCotangentMap (g ≫ r) r H p hp ≫ conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison f (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c ∧
        ∃ w : (SheafOfModules.restrictScalars ((sheafCompose J (forget₂ CommRingCat RingCat)).map β)).obj M ⟶
            (moduleDirectImage f).obj M,
          (∀ (V : Cᵒᵖ) (m : M.val.obj V), (w.val.app V).hom m = m) ∧
          ∀ (θ : cotangentKernelInQuotientRing r ⟶
            (SheafOfModules.restrictScalars ((sheafCompose J (forget₂ CommRingCat RingCat)).map β)).obj M),
          (∀ (V : C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
            Q.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
              cotangentKernelSectionValue r s) →
          (modulePullbackDirectImageAdjunction B R f).homEquiv _ _ (c ≫ θ') = θ ≫ w := by
  dsimp only
  obtain ⟨hc,hp,hg,c,hc',hsq⟩ := traceKernel_projection_conormal β Q.algebraMap Q.reduction P.reduction h P.algebraMap ha hr he he'
  obtain ⟨w,hw⟩ := traceKernel_direct_restrict β M
  refine ⟨hc,hp,hg,c,hsq,w.hom,hw,?_⟩
  intro θ ht
  exact traceKernel_projection_adjunct a β P Q h hinc θ ht θ' ht' c hc' w.hom (fun V => hw (op V))

end HodgeAtoms.Stack
