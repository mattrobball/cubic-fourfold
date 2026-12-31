module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import StacksFrontier.CategoryTheory.Functor.Derived.LeftDerivedCounitCommShift

import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison.api
public section
open CategoryTheory CategoryTheory.Sheaf DerivedCategory CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
local notation "cochain" => ComplexShape.up ℤ

/-- The derived pullback carries the shift structure obtained from its
derived counit. This makes pullback exact and the comparison on cochains commutes
with all shifts. -/
theorem bigJFixed_exact_boundary :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    ∃ c : (ringedToposTotalLeftPullback R S φ).CommShift ℤ,
      letI := c
      (ringedToposTotalLeftPullback R S φ).IsTriangulated ∧
      NatTrans.CommShift (ringedToposPullbackCochainComparison R S φ) ℤ := by
  let Lφ := ringedToposTotalLeftPullback R S φ
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let F := modulePullback R S φ
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let FH := F.mapHomotopyCategory cochain
  let q := HomotopyCategory.quotient ModR cochain
  let QhR := DerivedCategory.Qh (C := ModR)
  let QhS := DerivedCategory.Qh (C := ModS)
  let : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModR cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  let ε : QhR ⋙ Lφ ⟶ FH ⋙ QhS :=
    (FH ⋙ QhS).totalLeftDerivedCounit QhR (HomotopyCategory.quasiIso ModR cochain)
  let W := HomotopyCategory.quasiIso ModR cochain
  let : Lφ.IsLeftDerivedFunctor ε W :=
    inferInstanceAs (((FH ⋙ QhS).totalLeftDerived QhR W).IsLeftDerivedFunctor ε W)
  let := Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift Lφ ε W ℤ
  have := Stacks.CategoryTheory.Functor.IsLeftDerivedFunctor.natTrans_commShift Lφ ε W ℤ
  refine ⟨inferInstanceAs (Lφ.CommShift ℤ), ?_, ?_⟩
  · have hα_iso (X : HomotopyCategory ModR cochain)
        (hX : CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)) : IsIso (ε.app X) := by
      have := totalLeftPullbackFlatKFlatComparisonIsIso R S φ
      have hc : IsIso ((totalLeftPullbackFlatKFlatComparison R S φ).app ⟨X.as,hX⟩) := by infer_instance
      rw [totalLeftPullbackFlatKFlatComparison_app] at hc
      change IsIso (ε.app X ≫ QhS.map ((F.mapHomotopyCategoryFactors cochain).inv.app X.as)) at hc
      exact IsIso.of_isIso_comp_right _ (QhS.map ((F.mapHomotopyCategoryFactors cochain).inv.app X.as))
    apply Functor.isTriangulated_of_rightExtension Lφ ε
    intro X Y f
    let X₀ := QhR.objPreimage X
    let eX : QhR.obj X₀ ≅ X := QhR.objObjPreimageIso X
    let Y₀ := QhR.objPreimage Y
    let eY : QhR.obj Y₀ ≅ Y := QhR.objObjPreimageIso Y
    obtain ⟨SY⟩ := (FlatKResolution.exists R).1 Y₀.as
    let QY : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
      (HomotopyCategory.quotient _ _).obj SY.P
    let qY : QY ⟶ Y₀ := (HomotopyCategory.quotient _ _).map SY.toK
    have hqY : W qY := (HomotopyCategory.quotient_map_mem_quasiIso_iff SY.toK).2 SY.quasi_iso
    have : IsIso (QhR.map qY) := Localization.inverts QhR W qY hqY
    let eY' : QhR.obj QY ≅ Y := asIso (QhR.map qY) ≪≫ eY
    let f' : QhR.obj X₀ ⟶ QhR.obj QY := eX.hom ≫ f ≫ eY'.inv
    have : W.HasRightCalculusOfFractions := by
      dsimp only [W]
      rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
      infer_instance
    obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction (L := QhR) (W := W) f'
    obtain ⟨SZ⟩ := (FlatKResolution.exists R).1 rf.X'.as
    let QZ : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
      (HomotopyCategory.quotient _ _).obj SZ.P
    let qZ : QZ ⟶ rf.X' := (HomotopyCategory.quotient _ _).map SZ.toK
    have hqZ : W qZ := (HomotopyCategory.quotient_map_mem_quasiIso_iff SZ.toK).2 SZ.quasi_iso
    have : IsIso (QhR.map qZ) := Localization.inverts QhR W qZ hqZ
    let u : QZ ⟶ QY := qZ ≫ rf.f
    obtain ⟨u_ch, hu_ch⟩ := (HomotopyCategory.quotient _ _).map_surjective u
    let T := CochainComplex.mappingCone.triangleh u_ch
    have hT : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished u_ch
    have h1 : IsIso (ε.app T.obj₁) := hα_iso _ ⟨SZ.kFlat, SZ.flat_terms⟩
    have h2 : IsIso (ε.app T.obj₂) := hα_iso _ ⟨SY.kFlat, SY.flat_terms⟩
    have h3 : IsIso (ε.app T.obj₃) :=
      hα_iso _ ((FlatKResolution.subcategory_localization.{w, w} R).2.1 u_ch
        SZ.kFlat SY.kFlat SZ.flat_terms SY.flat_terms)
    refine ⟨T, hT, h1, h2, h3, ⟨Arrow.isoMk
      (asIso (QhR.map qZ) ≪≫ asIso (QhR.map rf.s) ≪≫ eX) eY' ?_⟩⟩
    simp only [Iso.trans_hom, asIso_hom, Arrow.mk_hom, Category.assoc]
    have hrf' : QhR.map rf.s ≫ f' = QhR.map rf.f := by
      rw [hrf]
      dsimp only [MorphismProperty.RightFraction.map]
      simp
    have hrf'' : QhR.map rf.f ≫ eY'.hom = QhR.map rf.s ≫ eX.hom ≫ f := by
      rw [← hrf']
      simp [f', Category.assoc]
    have hmor : T.mor₁ = u := hu_ch
    rw [hmor, Functor.map_comp, Category.assoc, hrf'']
  let τ : Q ⋙ Lφ ⟶ F.mapHomologicalComplex cochain ⋙ Q :=
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso ModR).inv Lφ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft q ε ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (F.mapHomotopyCategoryFactors cochain).hom QhS ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso ModS).hom
  change NatTrans.CommShift τ ℤ
  unfold τ
  infer_instance

end HodgeAtoms.Stack
