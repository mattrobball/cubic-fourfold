module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta.api
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-! # Composition comparison and derived pullback maps along maps of inverse images

The derived composition comparison is natural in the second morphism with respect to
ring-compatible (not necessarily invertible) maps of inverse images. -/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

variable {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison of ordinary module pullback is natural in the second morphism
with respect to ring-compatible maps of inverse images. -/
theorem modulePullbackCompIso_mapOfEta (ε : RingedToposMorphism R S)
    {π σ : RingedToposMorphism S T} (η : π.geometric.L ⟶ σ.geometric.L)
    (hη : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction σ.geometric).homEquiv S T
          σ.structureMap) ≫
      (conjugateEquiv σ.geometric.adj π.geometric.adj η).app
        ((sheafCompose H (forget CommRingCat.{w})).obj T) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv S T
          π.structureMap)) :
    modulePullbackMapOfEta (f := RingedToposMorphism.comp ε π)
        (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
        (ringedEtaCompat_whiskerLeft ε η hη) ≫ (modulePullbackCompIso ε σ).hom =
      (modulePullbackCompIso ε π).hom ≫
        Functor.whiskerLeft (modulePullback R S ε) (modulePullbackMapOfEta η hη) := by
  let adjε := modulePullbackDirectImageAdjunction R S ε
  let adjπ := modulePullbackDirectImageAdjunction S T π
  let adjσ := modulePullbackDirectImageAdjunction S T σ
  let adjεπ := modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp ε π)
  let adjεσ := modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp ε σ)
  have hcσ : conjugateEquiv (adjε.comp adjσ) adjεσ (modulePullbackCompIso ε σ).hom =
      (moduleDirectImageCompIso ε σ).hom := by
    rw [modulePullbackCompIso_def]
    exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv adjε adjσ adjεσ
      (moduleDirectImageCompIso ε σ)
  have hcπ : conjugateEquiv (adjε.comp adjπ) adjεπ (modulePullbackCompIso ε π).hom =
      (moduleDirectImageCompIso ε π).hom := by
    rw [modulePullbackCompIso_def]
    exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv adjε adjπ adjεπ
      (moduleDirectImageCompIso ε π)
  apply (conjugateEquiv (adjε.comp adjσ) adjεπ).injective
  rw [← conjugateEquiv_comp (adjε.comp adjσ) adjεσ adjεπ,
    ← conjugateEquiv_comp (adjε.comp adjσ) (adjε.comp adjπ) adjεπ,
    hcσ, hcπ, conjugateEquiv_whiskerLeft adjσ adjπ adjε]
  erw [modulePullbackMapOfEta_conjugateEquiv_apply, modulePullbackMapOfEta_conjugateEquiv_apply]
  apply NatTrans.ext
  funext M
  apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).map_injective
  let F := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let FS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let FT := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose H (forget AddCommGrpCat.{w})
  have h1 : F.map ((moduleDirectImageCompIso ε σ).hom.app M) = 𝟙 _ := rfl
  have h2 : F.map ((moduleDirectImageCompIso ε π).hom.app M) = 𝟙 _ := rfl
  have h3 : F.map ((moduleDirectImageMapOfEta (f := RingedToposMorphism.comp ε π)
        (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
        (ringedEtaCompat_whiskerLeft ε η hη)).app M) =
      ε.geometric.R.map ((conjugateEquiv σ.geometric.adj π.geometric.adj η).app (FT.obj M)) := by
    refine (moduleDirectImageMapOfEta_app_underlying _ _ M).trans ?_
    exact congrArg (fun u => u.app (FT.obj M))
      (conjugateEquiv_whiskerLeft σ.geometric.adj π.geometric.adj ε.geometric.adj η)
  have h4 : F.map ((moduleDirectImage ε).map ((moduleDirectImageMapOfEta η hη).app M)) =
      ε.geometric.R.map ((conjugateEquiv σ.geometric.adj π.geometric.adj η).app (FT.obj M)) := by
    change ε.geometric.R.map (FS.map ((moduleDirectImageMapOfEta η hη).app M)) = _
    exact congrArg ε.geometric.R.map (moduleDirectImageMapOfEta_app_underlying η hη M)
  change F.map ((moduleDirectImageCompIso ε σ).hom.app M ≫ _) =
    F.map ((moduleDirectImage ε).map ((moduleDirectImageMapOfEta η hη).app M) ≫
      (moduleDirectImageCompIso ε π).hom.app M)
  rw [F.map_comp, F.map_comp]
  exact (congrArg₂ (· ≫ ·) h1 h3).trans ((Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) h4 h2).symm))

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]

set_option backward.isDefEq.respectTransparency false in
/-- The derived composition comparison is natural in the second morphism with respect to
ring-compatible maps of inverse images. -/
theorem totalPullbackCompositionComparison_mapOfEta (ε : RingedToposMorphism R S)
    {π σ : RingedToposMorphism S T} (η : π.geometric.L ⟶ σ.geometric.L)
    (hη : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction σ.geometric).homEquiv S T
          σ.structureMap) ≫
      (conjugateEquiv σ.geometric.adj π.geometric.adj η).app
        ((sheafCompose H (forget CommRingCat.{w})).obj T) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv S T
          π.structureMap)) :
    letI : (modulePullback R S ε).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S ε).choose
    letI : ((modulePullback R S ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S ε).choose_spec.2
    letI : (modulePullback S T π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S T π).choose
    letI : ((modulePullback S T π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S T π).choose_spec.2
    letI : (modulePullback S T σ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S T σ).choose
    letI : ((modulePullback S T σ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S T σ).choose_spec.2
    letI : (modulePullback R T (RingedToposMorphism.comp ε π)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε π)).choose
    letI : ((modulePullback R T (RingedToposMorphism.comp ε π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε π)).choose_spec.2
    letI : (modulePullback R T (RingedToposMorphism.comp ε σ)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε σ)).choose
    letI : ((modulePullback R T (RingedToposMorphism.comp ε σ)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε σ)).choose_spec.2
    (totalPullbackCompositionComparison ε π).hom ≫
        Functor.whiskerLeft _ (ringedToposTotalLeftPullbackMapOfEta η hη) =
      ringedToposTotalLeftPullbackMapOfEta (f := RingedToposMorphism.comp ε π)
        (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
        (ringedEtaCompat_whiskerLeft ε η hη) ≫
        (totalPullbackCompositionComparison ε σ).hom := by
  letI : (modulePullback R S ε).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S ε).choose
  letI : ((modulePullback R S ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S ε).choose_spec.2
  letI : (modulePullback S T π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S T π).choose
  letI : ((modulePullback S T π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S T π).choose_spec.2
  letI : (modulePullback S T σ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S T σ).choose
  letI : ((modulePullback S T σ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S T σ).choose_spec.2
  letI : (modulePullback R T (RingedToposMorphism.comp ε π)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε π)).choose
  letI : ((modulePullback R T (RingedToposMorphism.comp ε π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε π)).choose_spec.2
  letI : (modulePullback R T (RingedToposMorphism.comp ε σ)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε σ)).choose
  letI : ((modulePullback R T (RingedToposMorphism.comp ε σ)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp ε σ)).choose_spec.2
  refine (cancel_mono (totalPullbackCompositionComparison ε σ).inv).mp ?_
  rw [Category.assoc ((ringedToposTotalLeftPullbackMapOfEta _ _)),
    Iso.hom_inv_id, Category.comp_id]
  refine ringedToposTotalLeftPullback_hom_ext (RingedToposMorphism.comp ε σ) _ _ (fun X => ?_)
  let shape := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) shape
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) shape
  let qT := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) shape
  let AC := (modulePullback R S ε).mapHomologicalComplex shape
  let eσ := Functor.mapHomologicalComplexCompIso (modulePullbackCompIso ε σ).symm shape
  let eπ := Functor.mapHomologicalComplexCompIso (modulePullbackCompIso ε π).symm shape
  let εA := (Functor.totalLeftDerivedCounit
        ((modulePullback R S ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
  let εPi := (Functor.totalLeftDerivedCounit
        ((modulePullback S T π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)))
  let εSig := (Functor.totalLeftDerivedCounit
        ((modulePullback S T σ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)))
  let εEPi := (Functor.totalLeftDerivedCounit
        ((modulePullback R T (RingedToposMorphism.comp ε π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
  let εESig := (Functor.totalLeftDerivedCounit
        ((modulePullback R T (RingedToposMorphism.comp ε σ)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
  have hcσ := (totalPullbackCompositionComparison_counit ε σ) X
  have hcπ := (totalPullbackCompositionComparison_counit ε π) X
  have hfacη := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac η hη)
    (qS.obj (AC.obj X))
  have hfacε := NatTrans.congr_app (ringedToposTotalLeftPullbackMapOfEta_fac
    (f := RingedToposMorphism.comp ε π) (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
    (ringedEtaCompat_whiskerLeft ε η hη)) (qR.obj X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    at hfacη hfacε
  have hnat := (ringedToposTotalLeftPullbackMapOfEta η hη).naturality (εA.app (qR.obj X))
  have hσinv : (totalPullbackCompositionComparison ε σ).inv.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
      εESig.app (qR.obj X) =
      (ringedToposTotalLeftPullback S T σ).map (εA.app (qR.obj X)) ≫
        εSig.app (qS.obj (AC.obj X)) ≫ DerivedCategory.Qh.map (qT.map (eσ.hom.app X)) := by
    have h := congrArg (fun u => (totalPullbackCompositionComparison ε σ).inv.app
      (DerivedCategory.Qh.obj (qR.obj X)) ≫ u ≫ DerivedCategory.Qh.map (qT.map (eσ.hom.app X))) hcσ
    simp only [Category.assoc] at h
    refine Eq.trans ?_ (h.symm.trans (Iso.inv_hom_id_app_assoc _ _ _))
    symm
    refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact (congrArg (fun u => DerivedCategory.Qh.map u) (qT.map_id _)).trans
      (DerivedCategory.Qh.map_id _)
  have hcochain : eπ.inv.app X ≫
      ((modulePullbackMapOfEta η hη).mapHomologicalComplex shape).app (AC.obj X) ≫
        eσ.hom.app X =
      ((modulePullbackMapOfEta (f := RingedToposMorphism.comp ε π)
        (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
        (ringedEtaCompat_whiskerLeft ε η hη)).mapHomologicalComplex shape).app X := by
    ext n : 1
    have h := congrArg (fun u => u.app (X.X n)) (modulePullbackCompIso_mapOfEta ε η hη)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
    change (modulePullbackCompIso ε π).hom.app (X.X n) ≫
      (modulePullbackMapOfEta η hη).app ((modulePullback R S ε).obj (X.X n)) ≫
      (modulePullbackCompIso ε σ).inv.app (X.X n) = _
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
  rw [hfacε, hσinv]
  have hn := (reassoc_of% hnat.symm)
  erw [hn, reassoc_of% hfacη]
  erw [reassoc_of% hcπ]
  refine congrArg (_ ≫ ·) ?_
  have h' : qT.map (eπ.inv.app X) ≫
      qT.map (((modulePullbackMapOfEta η hη).mapHomologicalComplex shape).app (AC.obj X)) ≫
      qT.map (eσ.hom.app X) =
    qT.map (((modulePullbackMapOfEta (f := RingedToposMorphism.comp ε π)
        (f' := RingedToposMorphism.comp ε σ) (Functor.whiskerLeft ε.geometric.L η :
      (RingedToposMorphism.comp ε π).geometric.L ⟶ (RingedToposMorphism.comp ε σ).geometric.L)
        (ringedEtaCompat_whiskerLeft ε η hη)).mapHomologicalComplex shape).app X)
      := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg qT.map hcochain
  refine Eq.trans ?_ (congrArg (fun u => DerivedCategory.Qh.map u) h')
  exact ((DerivedCategory.Qh.map_comp _ _).trans
    (congrArg (_ ≫ ·) (DerivedCategory.Qh.map_comp _ _))).symm

end CategoryTheory.Sheaf
