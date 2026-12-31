module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
local notation "cochain" => ComplexShape.up ℤ
local notation "Lφ" => ringedToposTotalLeftPullback R S φ

universe v u

set_option backward.isDefEq.respectTransparency false in
/-- The cochain comparison for the derived pullback is absolute. It stays a
left derived comparison after postcomposition with any functor. -/
@[blueprint "ringed_topos_pullback_absolute"]
theorem ringedToposPullbackAbsolute {E : Type u} [Category.{v} E]
    (T : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) ⥤ E) :
    (Lφ ⋙ T).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (ringedToposPullbackCochainComparison R S φ) T)
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) cochain) := by
  have h1 : (ringedToposTotalLeftPullback R S φ).IsLeftDerivedFunctor
      (ringedToposPullbackCochainComparison R S φ)
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) cochain) :=
    ringedToposTotalLeftPullback_onCochains R S φ
  let c := ComplexShape.up ℤ
  let P := modulePullback R S φ
  let hAdd : P.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI := hAdd
  let H := P.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := (SheafOfModules.{w} (ringCatSheaf S)))
  let Qh := DerivedCategory.Qh (C := (SheafOfModules.{w} (ringCatSheaf R)))
  let q := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) c
  let W_h := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  let LF := ringedToposTotalLeftPullback R S φ
  haveI HHas : H.HasLeftDerivedFunctor W_h := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  let α_h : Qh ⋙ LF ⟶ H := H.totalLeftDerivedCounit Qh W_h
  haveI hLeftH_raw : (H.totalLeftDerived Qh W_h).IsLeftDerivedFunctor α_h W_h := inferInstance
  haveI hLeftH : LF.IsLeftDerivedFunctor α_h W_h := hLeftH_raw
  haveI : CategoryTheory.Limits.HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    CategoryTheory.Limits.hasFilteredColimitsOfSize_shrink.{0, 0, w, w}
  haveI : CategoryTheory.AB5OfSize.{0, 0} (SheafOfModules.{w} (ringCatSheaf R)) :=
    CategoryTheory.AB5OfSize_shrink.{0, 0, w, w} _
  haveI : J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat.{w}) := inferInstance
  haveI : K.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat.{w}) := inferInstance
  haveI : HasWeakSheafify J AddCommGrpCat.{w} := inferInstance
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
  haveI : HasWeakSheafify K AddCommGrpCat.{w} := inferInstance
  haveI : K.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
  let Φ : CategoryTheory.LocalizerMorphism
      ((HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) c => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c) :=
    CategoryTheory.LocalizerMorphism.ofEq
      (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) c => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
      (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c)
      (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) c => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
      rfl
  haveI : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  have hDer : Φ.Derives H := by
    intro X Y f hf
    have hQ : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hf
    have hPull : QuasiIso (((modulePullback R S φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom.out) :=
      modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
            f.hom.out))) :=
      CategoryTheory.Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, H]
    rw [CategoryTheory.LocalizerMorphism.ofEq_functor, CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact hIso
  let α_hT : Qh ⋙ (LF ⋙ T) ⟶ H ⋙ T := (Functor.associator Qh LF T).inv ≫ Functor.whiskerRight α_h T
  haveI hLeftHT : (LF ⋙ T).IsLeftDerivedFunctor α_hT W_h :=
    CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_comp hDer α_h T
  haveI : (LF ⋙ T).IsRightKanExtension α_hT := hLeftHT.isRightKanExtension
  have hh : ((Functor.whiskeringLeft (CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) c) E).obj q).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let α'_T : (q ⋙ Qh) ⋙ (LF ⋙ T) ⟶ q ⋙ (H ⋙ T) :=
    (Functor.associator q Qh (LF ⋙ T)).hom ≫ Functor.whiskerLeft q α_hT
  have hRKE' : (LF ⋙ T).IsRightKanExtension α'_T :=
    HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α_hT q hh
  let eQ : (q ⋙ Qh) ≅ DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf R))) := DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))
  let αQ_T : DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf R))) ⋙ (LF ⋙ T) ⟶ q ⋙ (H ⋙ T) :=
    Functor.whiskerRight eQ.inv (LF ⋙ T) ≫ α'_T
  have hRKE_Q : (LF ⋙ T).IsRightKanExtension αQ_T := by
    constructor
    let e := Functor.rightExtensionEquivalenceOfIso₁ eQ (q ⋙ (H ⋙ T))
    have hp : Limits.PreservesLimitsOfSize.{0, 0} e.functor :=
      e.symm.toAdjunction.rightAdjoint_preservesLimits
    have hp' : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
      hp.preservesLimitsOfShape
    have hp'' : Limits.PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
    exact ⟨Limits.IsTerminal.isTerminalObj e.functor (Functor.RightExtension.mk (LF ⋙ T) α'_T)
      (Functor.isUniversalOfIsRightKanExtension (LF ⋙ T) α'_T)⟩
  let δ_T : q ⋙ (H ⋙ T) ⟶ ((P.mapHomologicalComplex c) ⋙ DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf S)))) ⋙ T :=
    (Functor.associator q H T).hom ≫ Functor.whiskerRight
      ((Functor.associator q (P.mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
        Functor.whiskerRight (P.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh ≫
        (Functor.associator (P.mapHomologicalComplex c) (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) c) DerivedCategory.Qh).hom ≫
        Functor.whiskerLeft (P.mapHomologicalComplex c) (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom) T
  have hIsoδ : IsIso δ_T := by
    dsimp only [δ_T]
    infer_instance
  have hcomp_T : (Functor.associator (DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf R)))) LF T).inv ≫
        Functor.whiskerRight (ringedToposPullbackCochainComparison R S φ) T
      = αQ_T ≫ δ_T := by
    unfold ringedToposPullbackCochainComparison
    dsimp only [αQ_T, α'_T, α_hT, δ_T, α_h]
    cat_disch
  rw [hcomp_T]
  exact ⟨inferInstance⟩

end CategoryTheory.Sheaf
