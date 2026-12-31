module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_factorizations
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.mate_on_complexes
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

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

/-- The derived localization of the degreewise action on complexes of the module base-change
comparison is invertible at a module placed in degree zero when the derived base-change comparison
is invertible there and the two pullback cochain comparisons are invertible at the relevant
complexes. -/
theorem isIso_Q_map_mapHomologicalComplex_of_derived_of_comparisons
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
    (hcompP : IsIso ((ringedToposPullbackCochainComparison S U p).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)))
    (hcompA : IsIso ((ringedToposPullbackCochainComparison R T a).app
      (((moduleDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))))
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
  haveI he : IsIso ((ringedToposPullbackCochainComparison S U p).app I) := hcompP
  haveI hB : IsIso ((unboundedTotalDirectImage q).map
      ((ringedToposPullbackCochainComparison S U p).app I)) :=
    Functor.map_isIso (unboundedTotalDirectImage q)
      ((ringedToposPullbackCochainComparison S U p).app I)
  haveI hC : IsIso ((ringedToposPullbackCochainComparison R T a).app (Fc.obj I)) := hcompA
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

/-- The base-change map of modules of a square of ringed topoi is invertible at a module when its
derived version is invertible at the module placed in degree zero, the module and its direct
image have no higher direct images, and the two pullback cochain comparisons are invertible at
the relevant complexes. -/
theorem isIso_modulePullbackSquareMate_of_derived_of_comparisons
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
    (hcompP : IsIso ((ringedToposPullbackCochainComparison S U p).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)))
    (hcompA : IsIso ((ringedToposPullbackCochainComparison R T a).app
      (((moduleDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))))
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
    isIso_Q_map_mapHomologicalComplex_of_derived_of_comparisons
      f p a q c₁ c₂ d M hv hv' hcompP hcompA hD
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

end HodgeAtoms
