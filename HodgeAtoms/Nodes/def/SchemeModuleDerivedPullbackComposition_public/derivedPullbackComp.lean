module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
import HodgeAtoms.Nodes.«def».SchemeModulePullbackKFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "Q" => DerivedCategory.Q
local notation "W" => HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)
local notation "cochains" => ComplexShape.up ℤ

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composite of the derived pullback localization comparisons, transported along
`AlgebraicGeometry.Scheme.Modules.pullbackComp`. -/
def derivedPullbackCompComparison :=
  letI : (Functor.mapHomologicalComplex (pullback g) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := Y.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback g).choose
  letI : (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback f).choose
  show Q ⋙ (L[g] ⋙ L[f]) ⟶
      (pullback (f ≫ g)).mapHomologicalComplex cochains ⋙ Q from
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight α[g] (L[f]) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ α[f] ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomologicalComplexCompIso (pullbackComp f g) cochains).hom Q

/-- The composite localization comparison gives a total left derived functor. -/
@[blueprint "AlgebraicGeometry.Scheme.Modules.derivedPullbackComp_isLeftDerived"]
theorem derivedPullbackComp_isLeftDerived :
    letI : (Functor.mapHomologicalComplex (pullback g) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := Y.Modules)).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) :=
      (hasAbsoluteLeftDerivedPullback g).choose
    letI : (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
      (hasAbsoluteLeftDerivedPullback f).choose
    (L[g] ⋙ L[f]).IsLeftDerivedFunctor (derivedPullbackCompComparison f g) W := by
  let : (Functor.mapHomologicalComplex (pullback g) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := Y.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback g).choose
  let : (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback f).choose
  let : MonoidalPreadditive Z.Modules := TauCeti.SheafOfModules.monoidalPreadditive Z.sheaf
  let : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  let : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let δOf : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      HomotopyCategory.quotient B.Modules cochains ⋙
        ((pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)) ≅
      (pullback h).mapHomologicalComplex cochains ⋙ DerivedCategory.Q (C := A.Modules) :=
    fun {A B} h =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((pullback h).mapHomotopyCategoryFactors cochains) DerivedCategory.Qh ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ((pullback h).mapHomologicalComplex cochains)
          (DerivedCategory.quotientCompQhIso A.Modules)
  have hTransfer : ∀ {A B : Scheme.{u}} (h : A ⟶ B)
      (LF : DerivedCategory B.Modules ⥤ DerivedCategory A.Modules)
      (α_h : DerivedCategory.Qh (C := B.Modules) ⋙ LF ⟶
        (pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)),
      LF.IsLeftDerivedFunctor α_h (HomotopyCategory.quasiIso B.Modules cochains) →
      LF.IsLeftDerivedFunctor
        (Functor.whiskerRight (DerivedCategory.quotientCompQhIso B.Modules).inv LF ≫
          ((Functor.associator (HomotopyCategory.quotient B.Modules cochains)
            (DerivedCategory.Qh (C := B.Modules)) LF).hom ≫
            Functor.whiskerLeft (HomotopyCategory.quotient B.Modules cochains) α_h) ≫
          (δOf h).hom)
        (HomologicalComplex.quasiIso B.Modules cochains) := by
    intro A B h LF α_h hLF_h
    have : LF.IsLeftDerivedFunctor α_h (HomotopyCategory.quasiIso B.Modules cochains) := hLF_h
    have hLF_ke : LF.IsRightKanExtension α_h :=
      (LF.isLeftDerivedFunctor_iff_isRightKanExtension α_h
        (HomotopyCategory.quasiIso B.Modules cochains)).mp inferInstance
    let q := HomotopyCategory.quotient B.Modules cochains
    let QhB := DerivedCategory.Qh (C := B.Modules)
    have hh : ((Functor.whiskeringLeft _ _ (DerivedCategory A.Modules)).obj q).FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful _
    let α' : (q ⋙ QhB) ⋙ LF ⟶
        q ⋙ ((pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)) :=
      (Functor.associator q QhB LF).hom ≫ Functor.whiskerLeft q α_h
    have hLF_ke' : LF.IsRightKanExtension α' :=
      HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α_h q hh
    let eQ := DerivedCategory.quotientCompQhIso B.Modules
    let αQ : DerivedCategory.Q (C := B.Modules) ⋙ LF ⟶
        q ⋙ ((pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)) :=
      Functor.whiskerRight eQ.inv LF ≫ α'
    have : LF.IsRightKanExtension αQ := by
      constructor
      let e := Functor.rightExtensionEquivalenceOfIso₁ eQ
        (q ⋙ ((pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)))
      have hp : Limits.PreservesLimitsOfSize.{0, 0} e.functor :=
        e.symm.toAdjunction.rightAdjoint_preservesLimits
      have hp' : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
        hp.preservesLimitsOfShape
      have hp'' : Limits.PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
      exact ⟨Limits.IsTerminal.isTerminalObj e.functor (Functor.RightExtension.mk LF α')
        (Functor.isUniversalOfIsRightKanExtension LF α')⟩
    have hLF_cochain : LF.IsLeftDerivedFunctor (αQ ≫ (δOf h).hom)
        (HomologicalComplex.quasiIso B.Modules cochains) := ⟨inferInstance⟩
    simpa [αQ, α', Category.assoc] using hLF_cochain
  have hDerOf : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      (CategoryTheory.LocalizerMorphism.ofEq (W₁ := (HomotopyCategory.quasiIso B.Modules cochains).inverseImage
        (ObjectProperty.ι (fun K : HomotopyCategory B.Modules cochains =>
          letI : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf
          CochainComplex.IsKFlat K.as ∧ ∀ k, _root_.Flat.{u} B.sheaf (K.as.X k))))
        (W₂ := HomotopyCategory.quasiIso B.Modules cochains) rfl).Derives
        ((pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)) := by
    intro A B h
    let : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf
    let : MonoidalPreadditive A.Modules := TauCeti.SheafOfModules.monoidalPreadditive A.sheaf
    intro K₁ K₂ φ hφ
    have hQ : QuasiIso φ.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hφ
    have hPull : QuasiIso (((pullback h).mapHomologicalComplex cochains).map φ.hom.out) :=
      (schemeModulePullbackPreservesKFlat h _ _ K₁.property.2 K₂.property.2
        K₁.property.1 K₂.property.1).2 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          (((pullback h).mapHomologicalComplex cochains).map φ.hom.out))) :=
      CategoryTheory.Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso A.Modules cochains) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    rw [CategoryTheory.Functor.comp_map, CategoryTheory.LocalizerMorphism.ofEq_functor,
      CategoryTheory.Functor.comp_map, ObjectProperty.ι_map,
      ← HomotopyCategory.quotient_map_out φ.hom]
    exact hIso
  have hCounitIso : ∀ {A B : Scheme.{u}} (h : A ⟶ B)
      [inst : ((pullback h).mapHomologicalComplex cochains ⋙
        DerivedCategory.Q (C := A.Modules)).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso B.Modules cochains)]
      (K : CochainComplex B.Modules ℤ),
      (let : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf;
        CochainComplex.IsKFlat K) →
      (∀ k, _root_.Flat.{u} B.sheaf (K.X k)) →
      IsIso ((Functor.totalLeftDerivedCounit
        ((pullback h).mapHomologicalComplex cochains ⋙ DerivedCategory.Q (C := A.Modules))
        (DerivedCategory.Q (C := B.Modules))
        (HomologicalComplex.quasiIso B.Modules cochains)).app K) := by
    intro A B h inst K hKF hFlat
    let : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf
    let Φ : CategoryTheory.LocalizerMorphism
        ((HomotopyCategory.quasiIso B.Modules cochains).inverseImage
          (ObjectProperty.ι (fun K : HomotopyCategory B.Modules cochains =>
            CochainComplex.IsKFlat K.as ∧ ∀ k, _root_.Flat.{u} B.sheaf (K.as.X k))))
        (HomotopyCategory.quasiIso B.Modules cochains) :=
      CategoryTheory.LocalizerMorphism.ofEq rfl
    have : Φ.IsLeftDerivabilityStructure :=
      CategoryTheory.Sheaf.kflatFlatTerms_isLeftDerivabilityStructure B.sheaf
    let H := (pullback h).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := A.Modules)
    have hDer : Φ.Derives H := hDerOf h
    let W_h := HomotopyCategory.quasiIso B.Modules cochains
    let QhB := DerivedCategory.Qh (C := B.Modules)
    let q := HomotopyCategory.quotient B.Modules cochains
    have : H.HasPointwiseLeftDerivedFunctor W_h := hDer.hasPointwiseLeftDerivedFunctor
    have : H.HasLeftDerivedFunctor W_h := inferInstance
    let LF := H.totalLeftDerived QhB W_h
    let α_h : QhB ⋙ LF ⟶ H := H.totalLeftDerivedCounit QhB W_h
    have : LF.IsLeftDerivedFunctor α_h W_h := inferInstance
    let αQδ := Functor.whiskerRight (DerivedCategory.quotientCompQhIso B.Modules).inv LF ≫
      ((Functor.associator q QhB LF).hom ≫ Functor.whiskerLeft q α_h) ≫ (δOf h).hom
    have : LF.IsLeftDerivedFunctor αQδ (HomologicalComplex.quasiIso B.Modules cochains) :=
      hTransfer h LF α_h inferInstance
    let F := (pullback h).mapHomologicalComplex cochains ⋙ DerivedCategory.Q (C := A.Modules)
    let L := F.totalLeftDerived (DerivedCategory.Q (C := B.Modules))
      (HomologicalComplex.quasiIso B.Modules cochains)
    let α := F.totalLeftDerivedCounit (DerivedCategory.Q (C := B.Modules))
      (HomologicalComplex.quasiIso B.Modules cochains)
    let e : LF ≅ L :=
      Functor.leftDerivedUnique L LF αQδ α (HomologicalComplex.quasiIso B.Modules cochains)
    have hcomm : Functor.whiskerLeft (DerivedCategory.Q (C := B.Modules)) e.hom ≫ α = αQδ := by
      simp [e]
    have hIso_h : IsIso (α_h.app (q.obj K)) := hDer.isIso' α_h ⟨q.obj K, hKF, hFlat⟩
    have : IsIso ((Functor.whiskerLeft q α_h).app K) := hIso_h
    have : IsIso (αQδ.app K) := by
      dsimp only [αQδ]
      simp only [NatTrans.comp_app]
      infer_instance
    have hcomp : (Functor.whiskerLeft (DerivedCategory.Q (C := B.Modules)) e.hom).app K ≫
        α.app K = αQδ.app K := by
      have := congrArg (fun τ : DerivedCategory.Q (C := B.Modules) ⋙ LF ⟶ F => τ.app K) hcomm
      simpa using this
    have hEq : α.app K =
        inv ((Functor.whiskerLeft (DerivedCategory.Q (C := B.Modules)) e.hom).app K) ≫ αQδ.app K := by
      rw [← hcomp]
      simp
    rw [hEq]
    infer_instance
  let ΦZ : CategoryTheory.LocalizerMorphism
      ((HomotopyCategory.quasiIso Z.Modules cochains).inverseImage
        (ObjectProperty.ι (fun K : HomotopyCategory Z.Modules cochains =>
          CochainComplex.IsKFlat K.as ∧ ∀ k, _root_.Flat.{u} Z.sheaf (K.as.X k))))
      (HomotopyCategory.quasiIso Z.Modules cochains) :=
    CategoryTheory.LocalizerMorphism.ofEq rfl
  have : ΦZ.IsLeftDerivabilityStructure :=
    CategoryTheory.Sheaf.kflatFlatTerms_isLeftDerivabilityStructure Z.sheaf
  let qZ := HomotopyCategory.quotient Z.Modules cochains
  let QhZ := DerivedCategory.Qh (C := Z.Modules)
  let eQZ := DerivedCategory.quotientCompQhIso Z.Modules
  let Hfg := (pullback (f ≫ g)).mapHomotopyCategory cochains ⋙ DerivedCategory.Qh (C := X.Modules)
  have hDer_fg : ΦZ.Derives Hfg := hDerOf (f ≫ g)
  have hhZ : ((Functor.whiskeringLeft _ _ (DerivedCategory X.Modules)).obj qZ).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let β := derivedPullbackCompComparison f g
  let τ' : qZ ⋙ (QhZ ⋙ (L[g] ⋙ L[f])) ⟶ qZ ⋙ Hfg :=
    (Functor.associator qZ QhZ (L[g] ⋙ L[f])).inv ≫
      Functor.whiskerRight eQZ.hom (L[g] ⋙ L[f]) ≫
      β ≫ (δOf (f ≫ g)).inv
  let τ_h : QhZ ⋙ (L[g] ⋙ L[f]) ⟶ Hfg := hhZ.preimage τ'
  have hτ_h : Functor.whiskerLeft qZ τ_h = τ' := hhZ.map_preimage τ'
  have hτ_h_iso : ∀ A, IsIso (τ_h.app (ΦZ.functor.obj A)) := by
    intro A
    have hK_KF : CochainComplex.IsKFlat A.obj.as := A.property.1
    have hK_flat : ∀ k, _root_.Flat.{u} Z.sheaf (A.obj.as.X k) := A.property.2
    have hPull_g := (schemeModulePullbackPreservesKFlat g A.obj.as A.obj.as
      hK_flat hK_flat hK_KF hK_KF).1
    have : IsIso (α[g].app A.obj.as) := hCounitIso g A.obj.as hK_KF hK_flat
    have : IsIso (α[f].app (((pullback g).mapHomologicalComplex cochains).obj A.obj.as)) :=
      hCounitIso f _ hPull_g.1 hPull_g.2
    have : IsIso (β.app A.obj.as) := by
      dsimp only [β, derivedPullbackCompComparison]
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
      infer_instance
    have hτ'_iso : IsIso (τ'.app A.obj.as) := by
      dsimp only [τ']
      simp only [NatTrans.comp_app]
      infer_instance
    dsimp only [ΦZ]
    rw [CategoryTheory.LocalizerMorphism.ofEq_functor]
    change IsIso (τ_h.app (qZ.obj A.obj.as))
    have hApp : τ_h.app (qZ.obj A.obj.as) = τ'.app A.obj.as := by
      have := congrArg (fun ν => ν.app A.obj.as) hτ_h
      simpa using this
    rw [hApp]
    exact hτ'_iso
  have hLF_h : (L[g] ⋙ L[f]).IsLeftDerivedFunctor τ_h
      (HomotopyCategory.quasiIso Z.Modules cochains) :=
    hDer_fg.isLeftDerivedFunctor_of_isIso τ_h hτ_h_iso
  have hLF_Q := hTransfer (f ≫ g) (L[g] ⋙ L[f]) τ_h hLF_h
  have hEq : Functor.whiskerRight eQZ.inv (L[g] ⋙ L[f]) ≫
      ((Functor.associator qZ QhZ (L[g] ⋙ L[f])).hom ≫ Functor.whiskerLeft qZ τ_h) ≫
      (δOf (f ≫ g)).hom = β := by
    rw [hτ_h]
    dsimp only [τ']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Functor.whiskerRight_comp_assoc, eQZ.inv_hom_id, Functor.whiskerRight_id']
    simp
  rwa [hEq] at hLF_Q


/-- The derived pullback composition isomorphism induced by successive localization
comparisons and the ordinary pullback composition isomorphism. This is the Lean witness
for the isomorphism supplied by `scheme_module_derived_pullback_composition`. -/
def derivedPullbackComp :=
  letI : (Functor.mapHomologicalComplex (pullback g) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := Y.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback g).choose
  letI : (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback f).choose
  letI : (Functor.mapHomologicalComplex (pullback (f ≫ g)) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) :=
    (hasAbsoluteLeftDerivedPullback (f ≫ g)).choose
  letI : (L[g] ⋙ L[f]).IsLeftDerivedFunctor (derivedPullbackCompComparison f g) W :=
    derivedPullbackComp_isLeftDerived (f := f) (g := g)
  show L[g] ⋙ L[f] ≅ L[f ≫ g] from
    Functor.leftDerivedUnique _ _ (derivedPullbackCompComparison f g) α[f ≫ g] W

end AlgebraicGeometry.Scheme.Modules
