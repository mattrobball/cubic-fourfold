module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».SchemeModulePullbackKFlat
import HodgeAtoms.Nodes.«def».SchemeStructureSheafKFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "Q" => DerivedCategory.Q
local notation "W" => HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)

/-- The native Zariski module pullback admits an absolute total left derivation.
Its localization comparison is invertible on the structure sheaf in degree zero. -/
@[blueprint "scheme_module_pullback_derivation"]
theorem hasAbsoluteLeftDerivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃ h : ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor W,
      let F := (pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q
      letI := h
      let L := F.totalLeftDerived (DerivedCategory.Q (C := Y.Modules)) W
      let α := F.totalLeftDerivedCounit (DerivedCategory.Q (C := Y.Modules)) W
      (∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : DerivedCategory X.Modules ⥤ E),
        (L ⋙ G).IsLeftDerivedFunctor
          ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α G) W) ∧
      IsIso (α.app ((CochainComplex.singleFunctor Y.Modules 0).obj
        (SheafOfModules.unit Y.ringCatSheaf))) := by
  haveI : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  haveI : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let c := ComplexShape.up ℤ
  let P := pullback f
  let H := P.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := X.Modules)
  let Φ : CategoryTheory.LocalizerMorphism
      ((HomotopyCategory.quasiIso Y.Modules c).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory Y.Modules c =>
          CochainComplex.IsKFlat X.as ∧ ∀ k, _root_.Flat.{u} Y.sheaf (X.as.X k))))
      (HomotopyCategory.quasiIso Y.Modules c) :=
    CategoryTheory.LocalizerMorphism.ofEq
      (W₁ := (HomotopyCategory.quasiIso Y.Modules c).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory Y.Modules c =>
          CochainComplex.IsKFlat X.as ∧ ∀ k, _root_.Flat.{u} Y.sheaf (X.as.X k))))
      (W₂ := HomotopyCategory.quasiIso Y.Modules c)
      (F := ObjectProperty.ι (fun X : HomotopyCategory Y.Modules c =>
        CochainComplex.IsKFlat X.as ∧ ∀ k, _root_.Flat.{u} Y.sheaf (X.as.X k)))
      rfl
  haveI : Φ.IsLeftDerivabilityStructure :=
    CategoryTheory.Sheaf.kflatFlatTerms_isLeftDerivabilityStructure Y.sheaf
  have hDer : Φ.Derives H := by
    intro A B g hg
    have hQ : QuasiIso g.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hg
    have hPull : QuasiIso ((P.mapHomologicalComplex c).map g.hom.out) :=
      (schemeModulePullbackPreservesKFlat f _ _ A.property.2 B.property.2
        A.property.1 B.property.1).2 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          ((P.mapHomologicalComplex c).map g.hom.out))) :=
      CategoryTheory.Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso X.Modules c) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, H]
    rw [CategoryTheory.LocalizerMorphism.ofEq_functor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_map, ObjectProperty.ι_map,
      ← HomotopyCategory.quotient_map_out g.hom]
    exact hIso
  let QhA := DerivedCategory.Qh (C := Y.Modules)
  let QhB := DerivedCategory.Qh (C := X.Modules)
  let q := HomotopyCategory.quotient Y.Modules c
  let W_h := HomotopyCategory.quasiIso Y.Modules c
  haveI : H.HasPointwiseLeftDerivedFunctor W_h := hDer.hasPointwiseLeftDerivedFunctor
  haveI HHas : H.HasLeftDerivedFunctor W_h := inferInstance
  let LF := H.totalLeftDerived QhA W_h
  let α_h : QhA ⋙ LF ⟶ H := H.totalLeftDerivedCounit QhA W_h
  haveI hLF_h : LF.IsLeftDerivedFunctor α_h W_h := inferInstance
  have hLF_ke : LF.IsRightKanExtension α_h :=
    (H.totalLeftDerived QhA W_h).isLeftDerivedFunctor_iff_isRightKanExtension α_h W_h |>.mp
      inferInstance
  have hh : ((Functor.whiskeringLeft _ _ (DerivedCategory X.Modules)).obj q).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let α' : (q ⋙ QhA) ⋙ LF ⟶ q ⋙ H :=
    (Functor.associator q QhA LF).hom ≫ Functor.whiskerLeft q α_h
  have hLF_ke' : LF.IsRightKanExtension α' :=
    HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α_h q hh
  let eQ := DerivedCategory.quotientCompQhIso Y.Modules
  let αQ : DerivedCategory.Q (C := Y.Modules) ⋙ LF ⟶ q ⋙ H :=
    Functor.whiskerRight eQ.inv LF ≫ α'
  haveI hLF_ke_Q : LF.IsRightKanExtension αQ := by
    constructor
    let e := Functor.rightExtensionEquivalenceOfIso₁ eQ (q ⋙ H)
    have hp : Limits.PreservesLimitsOfSize.{0, 0} e.functor :=
      e.symm.toAdjunction.rightAdjoint_preservesLimits
    have hp' : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
      hp.preservesLimitsOfShape
    have hp'' : Limits.PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
    exact ⟨Limits.IsTerminal.isTerminalObj e.functor (Functor.RightExtension.mk LF α')
      (Functor.isUniversalOfIsRightKanExtension LF α')⟩
  let δ : q ⋙ H ⟶ P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := X.Modules) :=
    (Functor.associator q (P.mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
      Functor.whiskerRight (P.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh ≫
      (Functor.associator (P.mapHomologicalComplex c) (HomotopyCategory.quotient X.Modules c)
        DerivedCategory.Qh).hom ≫
      Functor.whiskerLeft (P.mapHomologicalComplex c) (DerivedCategory.quotientCompQhIso X.Modules).hom
  haveI hδ : IsIso δ := by
    dsimp only [δ]
    infer_instance
  haveI hLF_cochain : LF.IsLeftDerivedFunctor (αQ ≫ δ) W := ⟨inferInstance⟩
  have h : ((pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor W :=
    Functor.HasLeftDerivedFunctor.mk' (LF := LF) (α := αQ ≫ δ) (L := DerivedCategory.Q)
  haveI := h
  let F := (pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q (C := X.Modules)
  let L := F.totalLeftDerived (DerivedCategory.Q (C := Y.Modules)) W
  let α := F.totalLeftDerivedCounit (DerivedCategory.Q (C := Y.Modules)) W
  haveI hL : L.IsLeftDerivedFunctor α W := inferInstance
  let e : LF ≅ L :=
    Functor.leftDerivedUnique L LF (αQ ≫ δ) α W
  have hcomm : Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom ≫ α = αQ ≫ δ := by
    simp [e]
  refine ⟨h, ?_, ?_⟩
  · intro E instE G
    let α_hT : QhA ⋙ (LF ⋙ G) ⟶ H ⋙ G :=
      (Functor.associator QhA LF G).inv ≫ Functor.whiskerRight α_h G
    haveI hLeftHT : (LF ⋙ G).IsLeftDerivedFunctor α_hT W_h :=
      hDer.isLeftDerivedFunctor_comp α_h G
    haveI : (LF ⋙ G).IsRightKanExtension α_hT := hLeftHT.isRightKanExtension
    have hhG : ((Functor.whiskeringLeft _ _ E).obj q).FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful _
    let α'_T : (q ⋙ QhA) ⋙ (LF ⋙ G) ⟶ q ⋙ (H ⋙ G) :=
      (Functor.associator q QhA (LF ⋙ G)).hom ≫ Functor.whiskerLeft q α_hT
    have hRKE' : (LF ⋙ G).IsRightKanExtension α'_T :=
      HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α_hT q hhG
    let αQ_T : DerivedCategory.Q (C := Y.Modules) ⋙ (LF ⋙ G) ⟶ q ⋙ (H ⋙ G) :=
      Functor.whiskerRight eQ.inv (LF ⋙ G) ≫ α'_T
    haveI hRKE_Q : (LF ⋙ G).IsRightKanExtension αQ_T := by
      constructor
      let e := Functor.rightExtensionEquivalenceOfIso₁ eQ (q ⋙ (H ⋙ G))
      have hp : Limits.PreservesLimitsOfSize.{0, 0} e.functor :=
        e.symm.toAdjunction.rightAdjoint_preservesLimits
      have hp' : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
        hp.preservesLimitsOfShape
      have hp'' : Limits.PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
      exact ⟨Limits.IsTerminal.isTerminalObj e.functor (Functor.RightExtension.mk (LF ⋙ G) α'_T)
        (Functor.isUniversalOfIsRightKanExtension (LF ⋙ G) α'_T)⟩
    let δ_T : q ⋙ (H ⋙ G) ⟶
        (P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := X.Modules)) ⋙ G :=
      (Functor.associator q H G).hom ≫ Functor.whiskerRight δ G
    haveI hIsoδ_T : IsIso δ_T := by
      dsimp only [δ_T]
      infer_instance
    have hcomp_T : ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (αQ ≫ δ) G) = αQ_T ≫ δ_T := by
      dsimp only [αQ_T, α'_T, α_hT, δ_T, αQ, α', α_h]
      cat_disch
    haveI hAbsLF : (LF ⋙ G).IsLeftDerivedFunctor
        ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (αQ ≫ δ) G) W := by
      rw [hcomp_T]
      exact ⟨inferInstance⟩
    let eG : (LF ⋙ G) ≅ (L ⋙ G) := Functor.isoWhiskerRight e G
    have hcommG : Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) eG.hom ≫
        ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α G) =
        ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (αQ ≫ δ) G) := by
      rw [← hcomm, show (Functor.isoWhiskerRight e G).hom = Functor.whiskerRight e.hom G from
        rfl, Functor.whiskerRight_comp]
      ext X
      simp
    exact (Functor.isLeftDerivedFunctor_iff_of_iso
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (αQ ≫ δ) G)
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α G) W eG hcommG).mp hAbsLF
  · let K0 : CochainComplex Y.Modules ℤ :=
      (CochainComplex.singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf)
    have hK0 : CochainComplex.IsKFlat K0 ∧ ∀ k, _root_.Flat.{u} Y.sheaf (K0.X k) :=
      schemeStructureSheafInKFlatSubcategory Y
    have hIso_h : IsIso (α_h.app (q.obj K0)) :=
      hDer.isIso' α_h ⟨q.obj K0, hK0.1, hK0.2⟩
    haveI : IsIso ((Functor.whiskerRight eQ.inv LF).app K0) := by
      infer_instance
    haveI : IsIso ((Functor.whiskerLeft q α_h).app K0) := hIso_h
    haveI : IsIso (αQ.app K0) := by
      dsimp only [αQ, α']
      simp only [CategoryTheory.NatTrans.comp_app]
      infer_instance
    haveI : IsIso ((αQ ≫ δ).app K0) := by
      simp only [CategoryTheory.NatTrans.comp_app]
      infer_instance
    have hcomp : (Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K0 ≫
        α.app K0 = (αQ ≫ δ).app K0 := by
      have := congrArg (fun τ : DerivedCategory.Q (C := Y.Modules) ⋙ LF ⟶ F => τ.app K0) hcomm
      simpa using this
    haveI : IsIso ((Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K0) := by
      infer_instance
    have hEq : α.app K0 =
        inv ((Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K0) ≫
          (αQ ≫ δ).app K0 := by
      rw [← hcomp]
      simp
    rw [hEq]
    infer_instance

end AlgebraicGeometry.Scheme.Modules
