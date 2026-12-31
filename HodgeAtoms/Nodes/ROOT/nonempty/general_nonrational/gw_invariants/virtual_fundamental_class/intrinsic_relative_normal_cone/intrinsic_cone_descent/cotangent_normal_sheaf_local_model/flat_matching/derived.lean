module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.derived_pullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem derivedPullbackIso_of_exact_composite
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    (v : Sheaf.RingedToposMorphism R T)
    {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} B]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (F : SheafOfModules.{u} (ringCatSheaf R) ⥤ B)
    (G : B ⥤ SheafOfModules.{u} (ringCatSheaf T))
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (b : Sheaf.modulePullback R T v ≅ F ⋙ G) :
    letI : (Sheaf.modulePullback R T v).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
    ∃ a : Sheaf.ringedToposTotalLeftPullback R T v ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory,
      ∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      a.hom.app (DerivedCategory.Q.obj X) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj X) =
        (Sheaf.ringedToposPullbackCochainComparison R T v).app X ≫
          DerivedCategory.Q.map ((NatIso.mapHomologicalComplex b (.up ℤ)).hom.app X) := by
  let : (Sheaf.modulePullback R T v).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
  let H := Sheaf.ringedToposTotalLeftPullback R T v
  let L := F.mapDerivedCategory ⋙ G.mapDerivedCategory
  let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
  let c := Sheaf.ringedToposPullbackCochainComparison R T v
  let i := NatIso.mapHomologicalComplex b (.up ℤ)
  let α : Q ⋙ H ⟶ Q ⋙ L :=
    { app := fun X => c.app X ≫ DerivedCategory.Q.map (i.hom.app X) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X)
      naturality := by
        intro X Y f
        have hi := congrArg DerivedCategory.Q.map (i.hom.naturality f)
        rw [Functor.map_comp, Functor.map_comp] at hi
        have hg := G.mapDerivedCategoryFactors.inv.naturality
          ((F.mapHomologicalComplex (.up ℤ)).map f)
        have hf := congrArg G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.naturality f)
        rw [Functor.map_comp, Functor.map_comp] at hf
        rw [← Category.assoc, c.naturality f]
        simp only [Category.assoc]
        apply congrArg (c.app X ≫ ·)
        erw [← Category.assoc, hi, Category.assoc]
        apply congrArg (DerivedCategory.Q.map (i.hom.app X) ≫ ·)
        erw [← Category.assoc, hg, Category.assoc, hf]
        rfl }
  have : IsIso α := by
    apply (NatTrans.isIso_iff_isIso_app α).mpr
    intro X
    obtain ⟨res⟩ := (FlatKResolution.exists R).1 X
    have : IsIso (α.app res.P) := by
      have : IsIso (c.app res.P) := Sheaf.cochainComparison_isIso_of_flat_kflat R T v res.P
        res.flat_terms res.kFlat
      dsimp only [α]
      infer_instance
    have : IsIso (Q.map res.toK) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ res.toK).mpr res.quasi_iso
    have h := α.naturality res.toK
    simp only [Functor.comp_map] at h
    rw [← isIso_comp_left_iff (H.map (Q.map res.toK)), h]
    infer_instance
  let ff := Localization.fullyFaithfulWhiskeringLeft Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (.up ℤ))
    (DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T)))
  let a : H ≅ L := ff.preimageIso (asIso α)
  refine ⟨a, fun X => ?_⟩
  have ha : a.hom.app (Q.obj X) = α.app X := NatTrans.congr_app (ff.map_preimage α) X
  rw [ha]
  dsimp only [α]
  simp only [Category.assoc]
  rw [← Category.assoc (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X)),
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app]
  erw [Category.comp_id]

end HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in

theorem exists_normalChartDerivedPullbackComparison {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
    let chart := normalChartSliceModules hX Z
    let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
    ∀ [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (R.over Z)))]
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T))],
    letI : (Sheaf.modulePullback R T η).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T η).choose
    ∀
      [PreservesFiniteLimits res] [PreservesFiniteColimits res] [res.Additive]
      [PreservesFiniteLimits chart] [PreservesFiniteColimits chart] [chart.Additive],
    ∃ e : dmStackDerivedPullback Z.v hX (algebraicSpace_isDeligneMumford Z.V) ≅
        (res.mapDerivedCategory (C₂ := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z)))) ⋙
          chart.mapDerivedCategory,
      normalChartDerivedPullbackComparison hX Z e := by
  intro Z R T res chart η locA locB locE h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨b, hb⟩ := IntegralSubstack.sectionOrderChartSliceComparison_normalized hX p hp
  obtain ⟨a, ha⟩ := derivedPullbackIso_of_exact_composite R T η
    (B := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))) res chart b
  exact ⟨a, (normalChartDerivedPullbackComparison_iff hX Z a).2 ⟨b, hb, ha⟩⟩

end HodgeAtoms.Stack
