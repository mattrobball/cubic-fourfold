module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverCochainPaste

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.derived_pullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

universe u
/-- Derive a module comparison for a triangle of stacks, allowing abstract
exact models for the two restrictions. -/
theorem chartTriangle_of_stacks {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))]
    (f : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y) (v : StackInGroupoids.Hom Z X)
    (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) v (k.vcomp f))
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} {T : A ⥤ (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))} {S : B ⥤ (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))}
    {P : (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⥤ A} {P' : (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⥤ B}
    [P.Additive] [P'.Additive] [F.Additive] [T.Additive] [S.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
    (r : P ⋙ F ≅ P')
    (a : dmStackDerivedPullback f hX hY ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
    (b : dmStackDerivedPullback v hX hZ ≅ P'.mapDerivedCategory ⋙ S.mapDerivedCategory)
    (δ : P.mapDerivedCategory ⋙ F.mapDerivedCategory ≅ P'.mapDerivedCategory) :
    let η := inducedEtaleRingedToposMorphism f hX hY
    let η' := inducedEtaleRingedToposMorphism v hX hZ
    let μ := inducedEtaleRingedToposMorphism k hY hZ
    let U := Sheaf.modulePullback.{u+1} _ _ η
    let V := Sheaf.modulePullback.{u+1} _ _ η'
    let W := Sheaf.modulePullback.{u+1} _ _ μ
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η).choose
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η').choose
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ μ).choose
    let τ := Sheaf.ringedToposPullbackCochainComparison _ _ μ
    let d := Sheaf.ringedToposPullbackCochainComparison _ _ η
    let d' := Sheaf.ringedToposPullbackCochainComparison _ _ η'
    let L := dmStackDerivedPullback k hY hZ
    let m := etaleModuleTwoIso l hX hZ ≪≫ etaleModuleCompIso f k hX hY hZ
    let g := dmEtaleDerivedTwoMorphism hX hZ l ≪≫ dmDerivedPullbackCompIso f k hX hY hZ
    ∀ [PreservesFiniteLimits W] [PreservesFiniteColimits W]
      (α : T ⋙ W ≅ F ⋙ S) (i : U ≅ P ⋙ T) (j : V ≅ P' ⋙ S),
    (∀ M, m.hom.app M ≫ W.map (i.hom.app M) ≫ α.hom.app (P.obj M) ≫
      S.map (r.hom.app M) = j.hom.app M) →
    (∀ K, a.hom.app (DerivedCategory.Q.obj K) ≫
      T.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      T.mapDerivedCategoryFactors.hom.app _ = d.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex i (ComplexShape.up ℤ)).hom.app K)) →
    (∀ K, b.hom.app (DerivedCategory.Q.obj K) ≫
      S.mapDerivedCategory.map (P'.mapDerivedCategoryFactors.hom.app K) ≫
      S.mapDerivedCategoryFactors.hom.app _ = d'.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex j (ComplexShape.up ℤ)).hom.app K)) →
    (∀ K, δ.hom.app (DerivedCategory.Q.obj K) ≫ P'.mapDerivedCategoryFactors.hom.app K =
      F.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso r (ComplexShape.up ℤ)).hom.app K)) →
    ∃ σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory,
    (∀ X, L.map (T.mapDerivedCategoryFactors.hom.app X) ≫ τ.app _ ≫
      DerivedCategory.Q.map ((mapCochainSquare α.hom).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
      S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
      S.mapDerivedCategoryFactors.hom.app _) ∧
    ∀ K, g.hom.app K ≫ L.map (a.hom.app K) ≫ σ.hom.app (P.mapDerivedCategory.obj K) ≫
      S.mapDerivedCategory.map (δ.hom.app K) = b.hom.app K := by
  intro η η' μ U V W τ d d' L m g _ _ α i j ho ha hb hδ
  let _ := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η).choose
  let _ := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η').choose
  let _ := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ μ).choose
  let τ₀ : DerivedCategory.Q ⋙ L ⟶ W.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := τ
  have : ∀ K, IsIso (τ₀.app K) := isIso_pullbackCochainComparison_of_exact μ
  have : IsIso τ₀ := NatIso.isIso_of_isIso_app τ₀
  exact chartRestriction_triangle α i j m r ho L τ₀ a b g δ d d' ha hb hδ
    (chartOver_cochain_paste f k hX hY hZ l)

end HodgeAtoms.Stack.CotangentLocal
