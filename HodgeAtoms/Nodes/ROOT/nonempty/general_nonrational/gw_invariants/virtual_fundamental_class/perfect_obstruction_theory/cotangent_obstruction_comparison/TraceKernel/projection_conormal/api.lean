module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a projection of extensions over a map of quotient rings on one
site, the boundary computation uses the given algebra map into the lifted ring. -/
theorem traceKernel_projection_conormal
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R A P : Sheaf J CommRingCat.{u+1}} {S T : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (β : R ⟶ S) (g : A ⟶ P) (r : P ⟶ R) (q : T ⟶ S)
    (h : P ⟶ T) (g' : A ⟶ T) (ha : g ≫ h = g') (hr : h ≫ q = r ≫ β)
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing r))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap q)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing q))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation r e) (he' : isCotangentConormalTruncation q e') :
    let f := ringedToposMorphismOfRingMap β
    let b := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app P ≫ h
    let a := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g'
    ∃ hc : (ringedInverseImage f.geometric).map (g ≫ r) ≫ f.structureMap = a ≫ q,
    let H := RingedToposMorphism.id R
    let η := RingedToposMorphism.Iso.refl H
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R H).choose_spec.2
    let l := RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J
    let p := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g
    let k := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap (g ≫ r))
    let t := (totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison R).app k
    ∃ hp : (ringedInverseImage H.geometric).map (g ≫ r) ≫ H.structureMap = p ≫ r,
      l.inv.app A ≫ p = g ∧
      ∃ c : (modulePullback R S f).obj (cotangentKernelInQuotientRing r) ⟶
        cotangentKernelInQuotientRing q,
        isConormalSectionMap r q f b c ∧
        ringedToposCotangentMap (g ≫ r) q f _ hc ≫ conormalTruncationMap e' =
          (ringedToposTotalLeftPullback R S f).map
            (t.inv ≫ ringedToposCotangentMap (g ≫ r) r H p hp ≫ conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison f (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c := by
  intro f b a
  let l := RingedToposMorphism.inverseImageIdentityComparison J
  have hb : (ringedInverseImage f.geometric).map r ≫ f.structureMap = b ≫ q := by
    change (ringedInverseImage (GeometricMorphism.id J)).map r ≫ l.hom.app R ≫ β =
      (l.hom.app P ≫ h) ≫ q
    rw [← Category.assoc, l.hom.naturality, Category.assoc, Category.assoc, hr]
    rfl
  have ha' : (ringedInverseImage f.geometric).map g ≫ b = a := by
    change (ringedInverseImage (GeometricMorphism.id J)).map g ≫ l.hom.app P ≫ h =
      l.hom.app A ≫ g'
    rw [← Category.assoc, l.hom.naturality, Category.assoc, ← ha]
    rfl
  have hc : (ringedInverseImage f.geometric).map (g ≫ r) ≫ f.structureMap =
      ((ringedInverseImage f.geometric).map g ≫ b) ≫ q := by
    rw [Functor.map_comp, Category.assoc, hb]
    exact (Category.assoc _ b q).symm
  unfold a
  change (ringedInverseImage f.geometric).map g ≫ b =
    (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g' at ha'
  rw [← ha']
  exact ⟨hc, traceKernel_conormal_paste f g r q b hb hc he he'⟩

end HodgeAtoms.Stack
