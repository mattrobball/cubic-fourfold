module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.mate_on_complexes
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import Mathlib.Algebra.Homology.Additive
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso

public noncomputable section

open CategoryTheory Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe w

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1

variable {C D B E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} B]
  [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {L : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf H CommRingCat.{w}} {U : Sheaf L CommRingCat.{w}}

/-- For any integer degree, the derived-to-degreewise pullback comparison is invertible on a
finite locally free module placed in that degree. -/
theorem isIso_pullbackCochainComparison_single_of_finiteLocallyFree
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) (n : ℤ) :
    IsIso ((ringedToposPullbackCochainComparison R S φ).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M)) := by
  have hFlat : Flat.{w} R M := Sheaf.isFiniteLocallyFree_flat R M hM
  haveI := hFlat.1
  haveI := hFlat.2
  let ModA := SheafOfModules.{w} (ringCatSheaf R)
  let Xc : CochainComplex ModA ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M
  have hXflat : ∀ k : ℤ, Flat.{w} R (Xc.X k) := by
    intro k
    by_cases hk : k = n
    · subst hk
      simpa only [Xc, HomologicalComplex.single_obj_X_self] using hFlat
    · have hz : IsZero (Xc.X k) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M k hk
      exact Sheaf.isZero_flat R (Xc.X k) hz
  have hXkflat : CochainComplex.IsKFlat Xc := CochainComplex.isKFlat_single_of_flat M n
  exact Sheaf.cochainComparison_isIso_of_flat_kflat R S φ Xc hXflat hXkflat

/-- The derived base-change map of a square of ringed topoi is invertible at a module placed in
any degree when the base-change map of modules is invertible there, the module and its direct
image are finite locally free, and the module and its pullback have no higher direct images. -/
theorem isIso_derivedSquareMate_single_of_finiteLocallyFree
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    [(moduleDirectImage f).Additive] [(moduleDirectImage q).Additive]
    [(modulePullback S U p).Additive] [(modulePullback R T a).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) M)
    (hfMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) ((moduleDirectImage f).obj M))
    (hm : IsIso ((modulePullbackSquareMate f p a q c₁ c₂ d).app M))
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (hv' : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage q).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf U)) 0).obj
            ((modulePullback S U p).obj M)))))
    (n : ℤ) :
    IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj M)) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  obtain ⟨rho, hrho, hrhoK⟩ := exists_directImageCochainUnit f
  obtain ⟨rho', hrho', hrhoK'⟩ := exists_directImageCochainUnit q
  let I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M
  have h1 : IsIso (rho.app I) := isIso_directImageCochainUnit_single f rho hrhoK M hv n
  have h2 : IsIso (rho'.app
      (((modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    (NatTrans.isIso_app_iff_of_iso rho'
      ((HomologicalComplex.singleMapHomologicalComplex (modulePullback S U p)
        (ComplexShape.up ℤ) n).app M)).mpr
      (isIso_directImageCochainUnit_single q rho' hrhoK' _ hv' n)
  have he : IsIso ((ringedToposPullbackCochainComparison S U p).app I) :=
    isIso_pullbackCochainComparison_single_of_finiteLocallyFree p M hMf n
  let eFiso : (((moduleDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
        ((moduleDirectImage f).obj M)) :=
    (HomologicalComplex.singleMapHomologicalComplex (moduleDirectImage f)
      (ComplexShape.up ℤ) n).app M
  let alpha := ringedToposPullbackCochainComparison R T a
  haveI hbase : IsIso (alpha.app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
        ((moduleDirectImage f).obj M))) :=
    isIso_pullbackCochainComparison_single_of_finiteLocallyFree a
      ((moduleDirectImage f).obj M) hfMf n
  haveI he' : IsIso (alpha.app
      (((moduleDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    (NatTrans.isIso_app_iff_of_iso alpha eFiso).mpr hbase
  have h5 : ∀ k, IsZero (I.X k) ∨ Nonempty (I.X k ≅ M) := by
    intro k
    by_cases hk : k = n
    · subst hk
      exact Or.inr ⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M⟩
    · exact Or.inl (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M k hk)
  rw [modulePullbackSquareMate_eq] at hm
  refine (NatTrans.isIso_app_iff_of_iso _
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app M)).mpr ?_
  exact isIso_mateEquiv_app_of_additive_at (ComplexShape.up ℤ)
    (modulePullbackDirectImageAdjunction R S f)
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj
    (ringedToposPullbackCochainComparison R S f) rho hrho
    (modulePullbackDirectImageAdjunction T U q)
    (derivedPullbackDirectImageAdjunction T U q).derivedAdj
    (ringedToposPullbackCochainComparison T U q) rho' hrho'
    (ringedToposPullbackCochainComparison S U p)
    (ringedToposPullbackCochainComparison R T a)
    (modulePullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso_cochain f p a q c₁ c₂ d) I M hm h5 h1 h2 he he'

/-- On homological complexes, the mate of the degreewise action of a square of additive functors
is the degreewise action of its mate. -/
theorem mateEquiv_mapHomologicalComplex_eq
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B']
    {P : B ⥤ A} {F : A ⥤ B} {P' : B' ⥤ A'} {F' : A' ⥤ B'}
    {E : A ⥤ A'} {E' : B ⥤ B'}
    [P.Additive] [F.Additive] [P'.Additive] [F'.Additive] [E.Additive] [E'.Additive]
    (adj : P ⊣ F) (adj' : P' ⊣ F') (s : E' ⋙ P' ⟶ P ⋙ E)
    {ι : Type*} (c : ComplexShape ι) (I : HomologicalComplex A c) :
    (mateEquiv (adj.mapHomologicalComplex c) (adj'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
        P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I =
      (NatTrans.mapHomologicalComplex
        (mateEquiv adj adj' s).natTrans c).app I := by
  ext k
  simp [mateEquiv_apply]

/-- The derived localization of the degreewise action on complexes of the module base-change
comparison is invertible at a module placed in degree zero when the derived base-change comparison
is invertible there and the module and its direct image are finite locally free. -/
theorem isIso_Q_map_mapHomologicalComplex_of_derived
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [hT : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    [(moduleDirectImage f).Additive] [(moduleDirectImage q).Additive]
    [(modulePullback S U p).Additive] [(modulePullback R T a).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) M)
    (hfMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) ((moduleDirectImage f).obj M))
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (hv' : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage q).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf U)) 0).obj
            ((modulePullback S U p).obj M)))))
    (hD : IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))) :
    IsIso ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).map
      ((NatTrans.mapHomologicalComplex
        (mateEquiv (modulePullbackDirectImageAdjunction R S f)
          (modulePullbackDirectImageAdjunction T U q)
          (modulePullbackSquareIso f p a q c₁ c₂ d).hom).natTrans
        (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf S))
          (ComplexShape.up ℤ) 0).obj M))) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  obtain ⟨rho, hrho, hrhoK⟩ := exists_directImageCochainUnit f
  obtain ⟨rho', hrho', hrhoK'⟩ := exists_directImageCochainUnit q
  let I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  let Fc := (moduleDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ)
  let Ec := (modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ)
  let SourceFun := moduleDirectImage f ⋙ modulePullback R T a
  let TargetFun := modulePullback S U p ⋙ moduleDirectImage q
  let mateTerm : SourceFun ⟶ TargetFun :=
    (mateEquiv (modulePullbackDirectImageAdjunction R S f)
      (modulePullbackDirectImageAdjunction T U q)
      (modulePullbackSquareIso f p a q c₁ c₂ d).hom).natTrans
  let mateComplex :=
    mateEquiv
      ((modulePullbackDirectImageAdjunction R S f).mapHomologicalComplex (ComplexShape.up ℤ))
      ((modulePullbackDirectImageAdjunction T U q).mapHomologicalComplex (ComplexShape.up ℤ))
      (show (modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (modulePullback T U q).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
        (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ) from
        NatTrans.mapHomologicalComplex (modulePullbackSquareIso f p a q c₁ c₂ d).hom
          (ComplexShape.up ℤ))
  let QT := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))
  haveI h1 : IsIso (rho.app I) :=
    isIso_directImageCochainUnit_single f rho hrhoK M hv 0
  haveI h2 : IsIso (rho'.app (Ec.obj I)) :=
    (NatTrans.isIso_app_iff_of_iso rho'
      ((HomologicalComplex.singleMapHomologicalComplex (modulePullback S U p)
        (ComplexShape.up ℤ) 0).app M)).mpr
      (isIso_directImageCochainUnit_single q rho' hrhoK' _ hv' 0)
  haveI hX : IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app
        ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))).obj I)) :=
    (NatTrans.isIso_app_iff_of_iso
      (mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
        (derivedPullbackDirectImageAdjunction T U q).derivedAdj
        (totalPullbackSquareIso f p a q c₁ c₂ d).hom)
      ((DerivedCategory.singleFunctorIsoCompQ
        (SheafOfModules.{w} (ringCatSheaf S)) 0).app M)).mp hD
  haveI hA : IsIso ((ringedToposTotalLeftPullback R T a).map (rho.app I)) :=
    Functor.map_isIso (ringedToposTotalLeftPullback R T a) (rho.app I)
  haveI he : IsIso ((ringedToposPullbackCochainComparison S U p).app I) :=
    isIso_pullbackCochainComparison_single_of_finiteLocallyFree p M hMf 0
  haveI hB : IsIso ((unboundedTotalDirectImage q).map
      ((ringedToposPullbackCochainComparison S U p).app I)) :=
    Functor.map_isIso (unboundedTotalDirectImage q)
      ((ringedToposPullbackCochainComparison S U p).app I)
  let eFiso : (Fc.obj I) ≅
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        ((moduleDirectImage f).obj M)) :=
    (HomologicalComplex.singleMapHomologicalComplex (moduleDirectImage f)
      (ComplexShape.up ℤ) 0).app M
  let alpha := ringedToposPullbackCochainComparison R T a
  haveI hbase : IsIso (alpha.app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        ((moduleDirectImage f).obj M))) :=
    isIso_pullbackCochainComparison_single_of_finiteLocallyFree a
      ((moduleDirectImage f).obj M) hfMf 0
  haveI hC : IsIso (alpha.app (Fc.obj I)) :=
    (NatTrans.isIso_app_iff_of_iso alpha eFiso).mpr hbase
  have hmain := mateEquiv_app_of_complexes
    ((modulePullbackDirectImageAdjunction R S f).mapHomologicalComplex (ComplexShape.up ℤ))
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj
    (ringedToposPullbackCochainComparison R S f) rho hrho
    ((modulePullbackDirectImageAdjunction T U q).mapHomologicalComplex (ComplexShape.up ℤ))
    (derivedPullbackDirectImageAdjunction T U q).derivedAdj
    (ringedToposPullbackCochainComparison T U q) rho' hrho'
    (ringedToposPullbackCochainComparison S U p)
    (ringedToposPullbackCochainComparison R T a)
    (show (modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (modulePullback T U q).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ) from
      NatTrans.mapHomologicalComplex (modulePullbackSquareIso f p a q c₁ c₂ d).hom
        (ComplexShape.up ℤ))
    (totalPullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso_cochain f p a q c₁ c₂ d) I
  have hDcomp : IsIso
      ((ringedToposPullbackCochainComparison R T a).app (Fc.obj I) ≫
        QT.map (mateComplex.app I) ≫ rho'.app (Ec.obj I)) := by
    dsimp only [mateComplex]
    rw [← hmain]
    exact IsIso.comp_isIso' hA (IsIso.comp_isIso' hX hB)
  haveI hDE : IsIso (QT.map (mateComplex.app I) ≫ rho'.app (Ec.obj I)) :=
    IsIso.of_isIso_comp_left
      ((ringedToposPullbackCochainComparison R T a).app (Fc.obj I)) _
  haveI hDmap : IsIso (QT.map (mateComplex.app I)) :=
    IsIso.of_isIso_comp_right (QT.map (mateComplex.app I)) (rho'.app (Ec.obj I))
  have hmateEq : mateComplex.app I =
      (NatTrans.mapHomologicalComplex mateTerm (ComplexShape.up ℤ)).app I :=
    mateEquiv_mapHomologicalComplex_eq
      (modulePullbackDirectImageAdjunction R S f)
      (modulePullbackDirectImageAdjunction T U q)
      (modulePullbackSquareIso f p a q c₁ c₂ d).hom
      (ComplexShape.up ℤ) I
  haveI hQmate : IsIso (QT.map
      ((NatTrans.mapHomologicalComplex mateTerm (ComplexShape.up ℤ)).app I)) := by
    exact hmateEq ▸ hDmap
  exact hQmate

/-- In a category, if `a ≫ b = c ≫ d` and `a`, `b`, `c` are isomorphisms, then `d` is an
isomorphism. -/
theorem isIso_of_eq_comp_of_isos
    {D : Type*} [Category D] {X1 X2 X3 X4 : D}
    {a : X1 ⟶ X2} {b : X2 ⟶ X3} {c : X1 ⟶ X4} {d : X4 ⟶ X3}
    (hh : a ≫ b = c ≫ d) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) : IsIso d := by
  haveI : IsIso a := ha
  haveI : IsIso b := hb
  haveI : IsIso c := hc
  have h1 : IsIso (a ≫ b) := IsIso.comp_isIso' ha hb
  rw [hh] at h1
  exact IsIso.of_isIso_comp_left c d

/-- If a functor `sT` is naturally isomorphic to `singT` followed by `Q`, and `Q` sends
`singT` of a morphism to an isomorphism, then `sT` sends that morphism to an isomorphism. -/
theorem isIso_map_of_natIso_single
    {B Comp D : Type*} [Category B] [Category Comp] [Category D]
    {Q : Comp ⥤ D} {sT : B ⥤ D} {singT : B ⥤ Comp}
    (e : sT ≅ singT ⋙ Q) {X Y : B} (f : X ⟶ Y)
    (h : IsIso (Q.map (singT.map f))) : IsIso (sT.map f) := by
  have hnatural := e.hom.naturality f
  have hXiso : IsIso (e.hom.app X) := inferInstance
  haveI hYiso : IsIso (e.hom.app Y) := inferInstance
  haveI hTcomp : IsIso (sT.map f ≫ e.hom.app Y) := by
    rw [hnatural]
    exact IsIso.comp_isIso' hXiso h
  exact IsIso.of_isIso_comp_right (sT.map f) (e.hom.app Y)

/-- The base-change map of modules of a square of ringed topoi is invertible at a finite locally
free module when its derived version is invertible at the module placed in degree zero and the
module and its direct image are finite locally free. -/
theorem isIso_modulePullbackSquareMate_of_derived
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [hT : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    [(moduleDirectImage f).Additive] [(moduleDirectImage q).Additive]
    [(modulePullback S U p).Additive] [(modulePullback R T a).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) M)
    (hfMf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) ((moduleDirectImage f).obj M))
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (hv' : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage q).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf U)) 0).obj
            ((modulePullback S U p).obj M)))))
    (hD : IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))) :
    IsIso ((modulePullbackSquareMate f p a q c₁ c₂ d).app M) := by
  let SourceFun := moduleDirectImage f ⋙ modulePullback R T a
  let TargetFun := modulePullback S U p ⋙ moduleDirectImage q
  let mateTerm : SourceFun ⟶ TargetFun :=
    (mateEquiv (modulePullbackDirectImageAdjunction R S f)
      (modulePullbackDirectImageAdjunction T U q)
      (modulePullbackSquareIso f p a q c₁ c₂ d).hom).natTrans
  let QT := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))
  let I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  haveI hQmate : IsIso (QT.map
      ((NatTrans.mapHomologicalComplex mateTerm (ComplexShape.up ℤ)).app I)) :=
    isIso_Q_map_mapHomologicalComplex_of_derived
      f p a q c₁ c₂ d M hMf hfMf hv hv' hD
  let sT := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf T)) 0
  let singT := CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf T)) 0
  haveI hSourceZero : SourceFun.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive SourceFun
  haveI hTargetZero : TargetFun.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive TargetFun
  have hNat := Stacks.HomologicalComplex.singleMapHomologicalComplex_natTrans
    (c := ComplexShape.up ℤ) mateTerm 0 M
  let SG := (HomologicalComplex.singleMapHomologicalComplex TargetFun
    (ComplexShape.up ℤ) 0).hom.app M
  let SF := (HomologicalComplex.singleMapHomologicalComplex SourceFun
    (ComplexShape.up ℤ) 0).hom.app M
  have hQnat := congrArg QT.map hNat
  simp only [Functor.map_comp] at hQnat
  haveI hSG : IsIso (QT.map SG) := by
    dsimp only [SG]
    infer_instance
  haveI hSF : IsIso (QT.map SF) := by
    dsimp only [SF]
    infer_instance
  haveI hQsing : IsIso (QT.map (singT.map (mateTerm.app M))) :=
    isIso_of_eq_comp_of_isos hQnat hQmate hSG hSF
  haveI hSTmap : IsIso (sT.map (mateTerm.app M)) :=
    isIso_map_of_natIso_single
      (DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{w} (ringCatSheaf T)) 0)
      (mateTerm.app M) hQsing
  let : sT.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful sT
  have hMateIso : IsIso (mateTerm.app M) :=
    (Functor.FullyFaithful.reflectsIsomorphisms ‹sT.FullyFaithful›).reflects (mateTerm.app M)
  rw [modulePullbackSquareMate_eq]
  simpa only [mateTerm] using hMateIso

/-- If the derived direct image of a module placed in degree zero has vanishing cohomology in
all nonzero degrees, then its derived direct image in every degree is isomorphic to the termwise
direct image of the module in that degree. -/
theorem directImage_single_iso (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(moduleDirectImage φ).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hv : ∀ q : ℤ, q ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (n : ℤ) :
    Nonempty ((unboundedTotalDirectImage φ).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj
        ((moduleDirectImage φ).obj M)) := by
  obtain ⟨rho, hrho, hrhoK⟩ := exists_directImageCochainUnit φ
  let I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M
  haveI hρ : IsIso (rho.app I) :=
    isIso_directImageCochainUnit_single φ rho hrhoK M hv n
  let eS : (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj M ≅
      (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))).obj I :=
    (DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{w} (ringCatSheaf S)) n).app M
  let eF : ((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj ((moduleDirectImage φ).obj M) :=
    (HomologicalComplex.singleMapHomologicalComplex (moduleDirectImage φ)
      (ComplexShape.up ℤ) n).app M
  let eR : (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
          ((moduleDirectImage φ).obj M)) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj
        ((moduleDirectImage φ).obj M) :=
    ((DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{w} (ringCatSheaf R)) n).symm).app ((moduleDirectImage φ).obj M)
  exact ⟨
    (unboundedTotalDirectImage φ).mapIso eS ≪≫
    (asIso (rho.app I)).symm ≪≫
    (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).mapIso eF ≪≫
    eR⟩

end HodgeAtoms
