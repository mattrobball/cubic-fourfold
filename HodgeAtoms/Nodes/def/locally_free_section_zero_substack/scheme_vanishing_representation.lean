module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

public section

open CategoryTheory CategoryTheory.MonoidalClosed Opposite AlgebraicGeometry
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme

universe u

private theorem pre_eq_zero_iff (X : Scheme.{u}) (F M : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) (u : M ⟶ F) :
    (pre u).app (𝟙_ X.Modules) = 0 ↔ u = 0 := by
  let E : FiniteLocallyFreeSheaf X := ⟨F, hF⟩
  have hiso : IsIso (TauCeti.doubleDualMap F) := by
    change IsIso (TauCeti.doubleDualMap E.obj)
    rw [← FiniteLocallyFreeSheaf.evalIso_hom_hom E]
    infer_instance
  have hzero {A B : X.Modules} :
      (pre (0 : A ⟶ B)).app (𝟙_ X.Modules) = 0 :=
    (internalHom.flip.obj (𝟙_ X.Modules)).map_zero _ _
  constructor
  · intro h
    apply (cancel_mono (TauCeti.doubleDualMap F)).mp
    rw [CategoryTheory.Limits.zero_comp, TauCeti.doubleDualMap_naturality, h, hzero,
      CategoryTheory.Limits.comp_zero]
  · rintro rfl
    exact hzero

private theorem pullback_pre_eq_zero_iff (X Y : Scheme.{u}) (f : X ⟶ Y)
    (F : Y.Modules) (hF : Scheme.Modules.isFiniteLocallyFree Y F)
    (s : 𝟙_ Y.Modules ⟶ F) :
    (Scheme.Modules.pullback f).map ((pre s).app (𝟙_ Y.Modules)) = 0 ↔
      (Scheme.Modules.pullback f).map s = 0 := by
  let E : FiniteLocallyFreeSheaf Y := ⟨F, hF⟩
  let O : FiniteLocallyFreeSheaf Y := ⟨𝟙_ Y.Modules,
    ObjectProperty.prop_unit (Scheme.Modules.isFiniteLocallyFree Y)⟩
  let : F.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj E).property
  have hcomp := (Scheme.Modules.pullback f).map_pre_app_comp_ihomComparison_app
    s (𝟙_ Y.Modules)
  have hiF : IsIso (((Scheme.Modules.pullback f).ihomComparison F).app (𝟙_ Y.Modules)) := by
    change IsIso (((Scheme.Modules.pullback f).ihomComparison E.obj).app (𝟙_ Y.Modules))
    rw [← FiniteLocallyFreeSheaf.pullbackIhomIso_hom E f]
    infer_instance
  have hiO : IsIso (((Scheme.Modules.pullback f).ihomComparison (𝟙_ Y.Modules)).app (𝟙_ Y.Modules)) := by
    change IsIso (((Scheme.Modules.pullback f).ihomComparison O.obj).app (𝟙_ Y.Modules))
    rw [← FiniteLocallyFreeSheaf.pullbackIhomIso_hom O f]
    infer_instance
  have hsource : (Scheme.Modules.pullback f).map ((pre s).app (𝟙_ Y.Modules)) = 0 ↔
      (pre ((Scheme.Modules.pullback f).map s)).app
        ((Scheme.Modules.pullback f).obj (𝟙_ Y.Modules)) = 0 := by
    constructor
    · intro h
      apply (cancel_epi (((Scheme.Modules.pullback f).ihomComparison F).app (𝟙_ Y.Modules))).mp
      rw [← hcomp, h, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
    · intro h
      apply (cancel_mono (((Scheme.Modules.pullback f).ihomComparison (𝟙_ Y.Modules)).app
        (𝟙_ Y.Modules))).mp
      rw [hcomp, h, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]
  have hn := (pre ((Scheme.Modules.pullback f).map s)).naturality
    (Scheme.Modules.pullbackObjUnitIso f).hom
  have htarget : (pre ((Scheme.Modules.pullback f).map s)).app
      ((Scheme.Modules.pullback f).obj (𝟙_ Y.Modules)) = 0 ↔
      (pre ((Scheme.Modules.pullback f).map s)).app (𝟙_ X.Modules) = 0 := by
    constructor
    · intro h
      apply (cancel_epi ((ihom ((Scheme.Modules.pullback f).obj F)).map
        (Scheme.Modules.pullbackObjUnitIso f).hom)).mp
      rw [hn, h, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
    · intro h
      apply (cancel_mono ((ihom ((Scheme.Modules.pullback f).obj (𝟙_ Y.Modules))).map
        (Scheme.Modules.pullbackObjUnitIso f).hom)).mp
      rw [← hn, h, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]
  have hpb : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj F) := by
    have h := ((FiniteLocallyFreeSheaf.pullback f).obj E).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
    exact h
  exact hsource.trans (htarget.trans (pre_eq_zero_iff X _ _ hpb _))

private theorem pullback_eq_zero_iff_affine (X Y : Scheme.{u}) (f : X ⟶ Y)
    (M : Y.Modules) (φ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback f).map φ = 0 ↔
      ∀ (U : Y.affineOpens) (m : Γ(M, U)), f.app U (φ.app U m) = 0 := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let α : M ⟶ (Scheme.Modules.pushforward f).obj (MonoidalCategory.tensorUnit X.Modules) := φ ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have he : a.homEquiv _ _ ((Scheme.Modules.pullback f).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom) = α := by
    exact (a.homEquiv_naturality_left φ (Scheme.Modules.pullbackObjUnitIso f).hom).trans
      (congrArg (φ ≫ ·)
        (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f))
  have hz : a.homEquiv M (MonoidalCategory.tensorUnit X.Modules) 0 = 0 := by
    simp only [Adjunction.homEquiv_unit, Functor.map_zero, CategoryTheory.Limits.comp_zero]
  have heq : (Scheme.Modules.pullback f).map φ = 0 ↔ α = 0 := by
    constructor
    · intro h
      rw [h, CategoryTheory.Limits.zero_comp, hz] at he
      exact he.symm
    · intro h
      have ht : (Scheme.Modules.pullback f).map φ ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom = 0 :=
        (a.homEquiv _ _).injective (by rw [he, h, hz])
      exact (cancel_mono (Scheme.Modules.pullbackObjUnitIso f).hom).mp
        (ht.trans (CategoryTheory.Limits.zero_comp).symm)
  apply heq.trans
  constructor
  · intro h U m
    exact congrArg (fun k => k.app U m) h
  · intro h
    apply (Scheme.Modules.toPresheaf Y).map_injective
    apply TopCat.Sheaf.hom_ext (B := fun U : Y.affineOpens => U.1) M.presheaf
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj
        (SheafOfModules.unit X.ringCatSheaf))) (by simpa using Y.isBasis_affineOpens)
    intro U
    ext m
    exact h U m

private theorem image_ideal_le_ker_iff (X Y : Scheme.{u}) (f : X ⟶ Y)
    (M : Y.Modules) [M.IsQuasicoherent]
    (φ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    φ.imageIdealSheaf ≤ f.ker ↔ (Scheme.Modules.pullback f).map φ = 0 := by
  rw [pullback_eq_zero_iff_affine X Y f M φ, Scheme.Hom.ker,
    Scheme.IdealSheafData.le_ofIdeals_iff]
  have hmem (U : Y.affineOpens) (a : Γ(Y, U)) :
      a ∈ φ.imageIdealSheaf.ideal U ↔ ∃ m : Γ(M, U), φ.app U m = a := by
    rw [Scheme.Modules.Hom.imageIdealSheaf_ideal]
    exact φ.mem_imageIdeal
  constructor
  · intro h U m
    exact h U ((hmem U _).mpr ⟨m, rfl⟩)
  · intro h U a ha
    obtain ⟨m, rfl⟩ := (hmem U a).mp ha
    exact h U m

/-- For an arbitrary scheme and a finite locally free module, with no constant-rank or
complex-base hypothesis, the zero subfunctor defined by a section is represented by the
closed subscheme of the ideal generated on affine opens by the canonical inclusion of the
categorical image of its dual evaluation. This ideal agrees on every affine open with the
ideal generated by dual evaluation itself. For every test morphism, factoring through this
closed subscheme is equivalent both to vanishing of the pulled-back section and to vanishing
of the pulled-back image inclusion; the latter uses that module pullback preserves the
epimorphism from the dual to its image, so no flatness is needed. -/
@[blueprint "def.locally_free_section_zero_substack.scheme_vanishing_representation"]
theorem scheme_vanishing_representation
    (T : Scheme.{u}) (F : T.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree T F)
    (s : SheafOfModules.unit T.ringCatSheaf ⟶ F) :
    letI := TauCeti.SheafOfModules.monoidalCategory T.sheaf
    letI := TauCeti.SheafOfModules.monoidalClosed T.sheaf
    letI : (SheafOfModules.dual.{u} F).IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent T).obj
        (FiniteLocallyFreeSheaf.dual ⟨F, hF⟩)).property
    let dualEvaluation : SheafOfModules.dual.{u} F ⟶
        SheafOfModules.unit T.ringCatSheaf :=
      (pre (C := T.Modules) (B := 𝟙_ T.Modules) s).app (𝟙_ T.Modules) ≫
        (MonoidalClosed.unitIsoSelf
          (X := SheafOfModules.unit T.ringCatSheaf)).hom
    let I : T.IdealSheafData := AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf dualEvaluation
    (∀ (U : T.affineOpens),
      Ideal.span (α := Γ(T, U))
        (Set.range (dualEvaluation.val.app (op (U : T.Opens)))) =
        Ideal.span (α := Γ(T, U)) (Set.range
          ((CategoryTheory.Abelian.image.ι dualEvaluation).val.app (op (U : T.Opens))))) ∧
    ∀ (S : Scheme.{u}) (f : S ⟶ T),
      ((∃ g : S ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔
        (Scheme.Modules.pullback f).map s = 0) ∧
      ((∃ g : S ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔
        (Scheme.Modules.pullback f).map (CategoryTheory.Abelian.image.ι
          dualEvaluation) = 0) := by
  let monoidalCategory := TauCeti.SheafOfModules.monoidalCategory T.sheaf
  let monoidalClosed := TauCeti.SheafOfModules.monoidalClosed T.sheaf
  let dualEvaluation : (CategoryTheory.ihom F).obj (𝟙_ T.Modules) ⟶
      SheafOfModules.unit T.ringCatSheaf :=
    (pre (C := T.Modules) (B := 𝟙_ T.Modules) s).app (𝟙_ T.Modules) ≫
      (@MonoidalClosed.unitIsoSelf _ _ monoidalCategory
        (SheafOfModules.unit T.ringCatSheaf)
        (monoidalClosed.closed (SheafOfModules.unit T.ringCatSheaf))).hom
  have hImage : ∀ (U : T.affineOpens),
      Ideal.span (α := Γ(T, U))
        (Set.range (dualEvaluation.val.app (op (U : T.Opens)))) =
      Ideal.span (α := Γ(T, U)) (Set.range
        ((CategoryTheory.Abelian.image.ι dualEvaluation).val.app (op (U : T.Opens)))) := by
    intro U
    let E : FiniteLocallyFreeSheaf T := ⟨F, hF⟩
    let D : FiniteLocallyFreeSheaf T := FiniteLocallyFreeSheaf.dual E
    have hdualQC : ((CategoryTheory.ihom F).obj (𝟙_ T.Modules)).IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent T).obj D).property
    have hunitQC : (SheafOfModules.unit T.ringCatSheaf).IsQuasicoherent := by
      infer_instance
    have hcoQC : (CategoryTheory.Limits.cokernel dualEvaluation).IsQuasicoherent := by
      exact @Modules.isQuasicoherent_cokernel T _ _ dualEvaluation hdualQC hunitQC
    have himageQC : (CategoryTheory.Abelian.image dualEvaluation).IsQuasicoherent := by
      change (CategoryTheory.Limits.kernel (CategoryTheory.Limits.cokernel.π
        dualEvaluation)).IsQuasicoherent
      exact @Scheme.Modules.isQuasicoherent_kernel T
        (SheafOfModules.unit T.ringCatSheaf)
        (CategoryTheory.Limits.cokernel dualEvaluation)
        (CategoryTheory.Limits.cokernel.π dualEvaluation) hunitQC hcoQC
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      apply Ideal.subset_span
      refine ⟨(CategoryTheory.Abelian.factorThruImage dualEvaluation).app U m, ?_⟩
      exact congrArg (fun k => k.app U m) (CategoryTheory.Abelian.image.fac dualEvaluation)
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      let factor := CategoryTheory.Abelian.factorThruImage dualEvaluation
      have hfactorEpi : Epi factor := CategoryTheory.Abelian.instEpiFactorThruImage _
      have hsurj : Function.Surjective
          (factor.app U) :=
        @Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen T _ _ factor
          hfactorEpi hdualQC himageQC U.1 U.2
      obtain ⟨x, rfl⟩ := hsurj m
      apply Ideal.subset_span
      exact ⟨x, (congrArg (fun k => k.app U x)
        (CategoryTheory.Abelian.image.fac dualEvaluation)).symm⟩
  constructor
  · exact hImage
  ·
    let : MonoidalCategory (SheafOfModules T.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory T.sheaf
    let : MonoidalClosed (SheafOfModules T.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed T.sheaf
    have hdualQC : (SheafOfModules.dual.{u} F).IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent T).obj
        (FiniteLocallyFreeSheaf.dual ⟨F, hF⟩)).property
    let d := dualEvaluation
    let I : T.IdealSheafData :=
      @Scheme.Modules.Hom.imageIdealSheaf T _ d hdualQC
    change ∀ (S : Scheme.{u}) (f : S ⟶ T),
      ((∃ g : S ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔
        (Scheme.Modules.pullback f).map s = 0) ∧
      ((∃ g : S ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔
        (Scheme.Modules.pullback f).map (CategoryTheory.Abelian.image.ι d) = 0)
    intro S f
    have hfactors : (∃ g : S ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔ I ≤ f.ker := by
      constructor
      · rintro ⟨g, hg⟩
        have h := g.le_ker_comp I.subschemeι
        rw [IdealSheafData.ker_subschemeι, hg] at h
        exact h
      · intro h
        have hk : I.subschemeι.ker ≤ f.ker := by
          simpa only [IdealSheafData.ker_subschemeι] using h
        exact ⟨IsClosedImmersion.lift I.subschemeι f hk,
          IsClosedImmersion.lift_fac I.subschemeι f hk⟩
    have hideal : I ≤ f.ker ↔ (Scheme.Modules.pullback f).map d = 0 :=
      @image_ideal_le_ker_iff S T f _ hdualQC d
    have hdual : (Scheme.Modules.pullback f).map d = 0 ↔
        (Scheme.Modules.pullback f).map s = 0 := by
      have hmap : (Scheme.Modules.pullback f).map d =
          (Scheme.Modules.pullback f).map
            ((pre (C := T.Modules) (B := 𝟙_ T.Modules) s).app (𝟙_ T.Modules)) ≫
            (Scheme.Modules.pullback f).map
              (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)).hom :=
        (Scheme.Modules.pullback f).map_comp _ _
      let e : SheafOfModules.dual.{u} (SheafOfModules.unit T.ringCatSheaf) ≅
          (𝟙_ T.Modules) :=
        MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)
      have hi : IsIso ((Scheme.Modules.pullback f).map
          (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)).hom) := by
        exact inferInstanceAs (IsIso ((Scheme.Modules.pullback f).mapIso e).hom)
      have hcancel :
          (Scheme.Modules.pullback f).map
            ((pre (C := T.Modules) (B := 𝟙_ T.Modules) s).app (𝟙_ T.Modules)) ≫
          (Scheme.Modules.pullback f).map
            (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)).hom = 0 ↔
          (Scheme.Modules.pullback f).map
            ((pre (C := T.Modules) (B := 𝟙_ T.Modules) s).app (𝟙_ T.Modules)) = 0 := by
        constructor
        · intro h
          exact (cancel_mono ((Scheme.Modules.pullback f).map e.hom)).mp
            (h.trans (CategoryTheory.Limits.zero_comp).symm)
        · intro h
          exact (congrArg (· ≫ (Scheme.Modules.pullback f).map e.hom) h).trans
            CategoryTheory.Limits.zero_comp
      exact (congrArg (fun k => k = 0) hmap).to_iff.trans
        (hcancel.trans (pullback_pre_eq_zero_iff S T f F hF s))
    have hι : (Scheme.Modules.pullback f).map d = 0 ↔
        (Scheme.Modules.pullback f).map (CategoryTheory.Abelian.image.ι d) = 0 := by
      have hfact : (Scheme.Modules.pullback f).map d =
          (Scheme.Modules.pullback f).map (CategoryTheory.Abelian.factorThruImage d) ≫
            (Scheme.Modules.pullback f).map (CategoryTheory.Abelian.image.ι d) := by
        exact (congrArg (Scheme.Modules.pullback f).map
          (CategoryTheory.Abelian.image.fac d)).symm.trans
          ((Scheme.Modules.pullback f).map_comp _ _)
      haveI : CategoryTheory.Epi (CategoryTheory.Abelian.factorThruImage d) :=
        CategoryTheory.Abelian.instEpiFactorThruImage d
      haveI := CategoryTheory.Functor.preservesEpimorphisms_of_adjunction
        (Scheme.Modules.pullbackPushforwardAdjunction f)
      have hepi : CategoryTheory.Epi ((Scheme.Modules.pullback f).map
          (CategoryTheory.Abelian.factorThruImage d)) :=
        CategoryTheory.Functor.map_epi _ _
      constructor
      · intro h
        apply (CategoryTheory.cancel_epi ((Scheme.Modules.pullback f).map
          (CategoryTheory.Abelian.factorThruImage d))).mp
        rw [← hfact, h, CategoryTheory.Limits.comp_zero]
      · intro h
        rw [hfact, h, CategoryTheory.Limits.comp_zero]
    exact ⟨hfactors.trans (hideal.trans hdual), hfactors.trans (hideal.trans hι)⟩

end AlgebraicGeometry.Scheme
