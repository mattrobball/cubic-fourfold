module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.«def».SchemeModulePullbackKFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- For every scheme morphism and every full subcategory of cochain complexes on the target
whose objects are K-flat and have flat terms, every component of the derived-pullback
comparison on that subcategory is an isomorphism. -/
@[blueprint "scheme_derived_pullback_comparison_iso"]
theorem schemeDerivedPullbackCounitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    ∀ (CY : ObjectProperty (CochainComplex AY ℤ)),
      (∀ K : CY.FullSubcategory,
        CochainComplex.IsKFlat K.obj ∧ ∀ n, _root_.Flat.{u} Y.sheaf (K.obj.X n)) →
    let c := fun K : CY.FullSubcategory =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫
          (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
    ∀ K : CY.FullSubcategory, IsIso (c K) := by
  haveI : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  haveI : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let c := ComplexShape.up ℤ
  let Ppb := Scheme.Modules.pullback f
  let H := Ppb.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := X.Modules)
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
    have hPull : QuasiIso ((Ppb.mapHomologicalComplex c).map g.hom.out) :=
      (AlgebraicGeometry.Scheme.Modules.schemeModulePullbackPreservesKFlat f _ _
        A.property.2 B.property.2 A.property.1 B.property.1).2 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          ((Ppb.mapHomologicalComplex c).map g.hom.out))) :=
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
    isRightKanExtension_precomp_of_fullyFaithful α_h q hh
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
  let δ : q ⋙ H ⟶ Ppb.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := X.Modules) :=
    (Functor.associator q (Ppb.mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
      Functor.whiskerRight (Ppb.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh ≫
      (Functor.associator (Ppb.mapHomologicalComplex c) (HomotopyCategory.quotient X.Modules c)
        DerivedCategory.Qh).hom ≫
      Functor.whiskerLeft (Ppb.mapHomologicalComplex c) (DerivedCategory.quotientCompQhIso X.Modules).hom
  haveI hδ : IsIso δ := by
    dsimp only [δ]
    infer_instance
  haveI hLF_cochain : LF.IsLeftDerivedFunctor (αQ ≫ δ)
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) := ⟨inferInstance⟩
  intro AY AX P W L a CY hCY cmp K
  let Ft := Ppb.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := X.Modules)
  let Wt := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  have ht : Ft.HasLeftDerivedFunctor Wt :=
    Functor.HasLeftDerivedFunctor.mk' (LF := LF) (α := αQ ≫ δ)
      (L := DerivedCategory.Q (C := Y.Modules))
  haveI := ht
  let Ld := Ft.totalLeftDerived (DerivedCategory.Q (C := Y.Modules)) Wt
  let αd : DerivedCategory.Q (C := Y.Modules) ⋙ Ld ⟶ Ft :=
    Ft.totalLeftDerivedCounit (DerivedCategory.Q (C := Y.Modules)) Wt
  haveI hLd : Ld.IsLeftDerivedFunctor αd Wt := inferInstance
  let e : LF ≅ Ld :=
    Functor.leftDerivedUnique Ld LF (αQ ≫ δ) αd Wt
  have hcomm : Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom ≫ αd = αQ ≫ δ := by
    simp [e]
  have hK := hCY K
  have hIso_h : IsIso (α_h.app (q.obj K.obj)) :=
    hDer.isIso' α_h ⟨q.obj K.obj, hK.1, hK.2⟩
  haveI : IsIso ((Functor.whiskerRight eQ.inv LF).app K.obj) := by
    infer_instance
  haveI : IsIso ((Functor.whiskerLeft q α_h).app K.obj) := hIso_h
  haveI : IsIso (αQ.app K.obj) := by
    dsimp only [αQ, α']
    simp only [CategoryTheory.NatTrans.comp_app]
    infer_instance
  haveI : IsIso ((αQ ≫ δ).app K.obj) := by
    simp only [CategoryTheory.NatTrans.comp_app]
    infer_instance
  have hcomp : (Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K.obj ≫
        αd.app K.obj = (αQ ≫ δ).app K.obj := by
    have := congrArg (fun τ : DerivedCategory.Q (C := Y.Modules) ⋙ LF ⟶ Ft => τ.app K.obj) hcomm
    simpa using this
  haveI : IsIso ((Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K.obj) := by
    infer_instance
  have hEq : αd.app K.obj =
      inv ((Functor.whiskerLeft (DerivedCategory.Q (C := Y.Modules)) e.hom).app K.obj) ≫
        (αQ ≫ δ).app K.obj := by
    rw [← hcomp]
    simp
  haveI : IsIso (αd.app K.obj) := by
    rw [hEq]
    infer_instance
  show IsIso (Ld.map ((DerivedCategory.quotientCompQhIso Y.Modules).hom.app K.obj) ≫
      αd.app K.obj ≫
        (DerivedCategory.quotientCompQhIso X.Modules).inv.app ((Ppb.mapHomologicalComplex c).obj K.obj))
  infer_instance

end HodgeAtoms
