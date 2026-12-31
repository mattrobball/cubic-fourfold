module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_scheme_transports_qc_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import StacksFrontier.Algebra.Homology.DerivedCategory.LeftDerivedOfExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackProjectionFormula
public section
namespace HodgeAtoms.Stack

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility on complexes for the exact pullback comparison.
Adapted from Stacks.Cohomology.DerivedPullbackOfToposHom.leftDerivedIsoMapDerivedCategoryOfIso_hom_app_Q. -/
theorem markedExactPullbackIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (f : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : Sheaf.modulePullback R S f ≅ G) :
    letI : (Sheaf.modulePullback R S f).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    ∃ a : Sheaf.ringedToposTotalLeftPullback R S f ≅ G.mapDerivedCategory,
      ∀ K : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        a.hom.app (DerivedCategory.Q.obj K) =
          (Sheaf.ringedToposPullbackCochainComparison R S f).app K ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K) ≫
              G.mapDerivedCategoryFactors.inv.app K := by
  let P := Sheaf.modulePullback R S f
  let : P.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let B := SheafOfModules.{w} (ringCatSheaf S)
  let c := ComplexShape.up ℤ
  let H := P.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := B)
  let Qh := DerivedCategory.Qh (C := A)
  let W := HomotopyCategory.quasiIso A c
  let : H.HasLeftDerivedFunctor W :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  let LF := Sheaf.ringedToposTotalLeftPullback R S f
  let α : Qh ⋙ LF ⟶ H := H.totalLeftDerivedCounit Qh W
  have hRK : LF.IsRightKanExtension α :=
    (H.totalLeftDerived Qh W).isLeftDerivedFunctor_iff_isRightKanExtension α W |>.mp inferInstance
  have : LF.IsLeftDerivedFunctor α W :=
    (LF.isLeftDerivedFunctor_iff_isRightKanExtension α W).mpr hRK
  refine ⟨Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso P G LF α e, fun K => ?_⟩
  have h := Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso_hom_app_Qh
    P G LF α e
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)
  have hn : LF.map ((DerivedCategory.quotientCompQhIso
      A).inv.app K) ≫
        (Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso P G
            LF α e).hom.app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) =
      (Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso P G
          LF α e).hom.app (DerivedCategory.Q.obj K) ≫
        G.mapDerivedCategory.map
        ((DerivedCategory.quotientCompQhIso
          A).inv.app K) :=
    (Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso P G
        LF α e).hom.naturality _
  have hfh := G.mapDerivedCategoryFactorsh_hom_app K
  have hq : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K)) ≫
      (DerivedCategory.quotientCompQhIso
        B).hom.app
          ((P.mapHomologicalComplex c).obj K) =
      (DerivedCategory.quotientCompQhIso
        B).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  have h1 : G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso
        A).inv.app K) ≫
      G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso
        A).hom.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have h3 : G.mapDerivedCategoryFactors.hom.app K ≫ G.mapDerivedCategoryFactors.inv.app K = 𝟙 _ :=
    Iso.hom_inv_id_app _ _
  have hmd : DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
      DerivedCategory.Qh.map
        ((Stacks.Homology.mapHomotopyCategoryIso e.symm (ComplexShape.up ℤ)).hom.app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K)) := by
    rw [← Functor.map_comp]
    congr 1
  have hk :
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K) =
          𝟙 _ := by
    rw [← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
      Iso.inv_hom_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id]
  have hqi := (DerivedCategory.quotientCompQhIso
    B).inv_hom_id_app
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  rw [Sheaf.ringedToposPullbackCochainComparison_app]
  erw [← h]
  simp only [Category.assoc]
  erw [reassoc_of% hn, hfh]
  simp only [Category.assoc]
  have hf : (P.mapHomotopyCategoryFactors c).hom.app K =
      𝟙 ((P.mapHomotopyCategory c).obj ((HomotopyCategory.quotient _ c).obj K)) := rfl
  erw [reassoc_of% h1, reassoc_of% hmd, hf, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hq, reassoc_of% hqi,
    reassoc_of% hk, h3, Category.comp_id]

end HodgeAtoms.Stack
