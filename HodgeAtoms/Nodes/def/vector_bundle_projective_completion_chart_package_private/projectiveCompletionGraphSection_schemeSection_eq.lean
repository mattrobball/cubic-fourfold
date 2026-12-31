module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The Hironaka section `s : T ⟶ P(F^∨)` determined by `q : F^∨ ⟶ 𝒪_T^∨` is, under the
isomorphism `P(F^∨) ≅ Proj(Sym F^∨)`, TauCeti's section of the relative projective bundle
attached to the invertible quotient `q`. -/
@[blueprint "projectiveCompletionGraphSection_schemeSection_eq"]
theorem projectiveCompletionGraphSection_schemeSection_eq {T : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf T)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    let s : T ⟶ Scheme.Modules.projectiveBundle D.obj :=
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
        (projectiveBundleπ_trivialDual_isIso T) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
          D.obj ODual.obj D.property ODual.property q hq
    let q₀ : D.obj ⟶ ODual.obj := (Scheme.Modules.pullbackId T).inv.app D.obj ≫ q
    let L : InvertibleSheaf T := ⟨ODual.obj, by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).obj = ODual.obj := by
        simp only [ODual, dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]; rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).property⟩
    let sTau := @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
      T D L q₀ (by
        have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj) :=
          @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))
        exact epi_comp' h1 hq)
    s = sTau ≫ (projectiveBundleIsoRelativeProj D).inv := by
  intro ODual D s q₀ L sTau
  letI : IsIso (Scheme.Modules.projectiveBundleπ ODual.obj) :=
    projectiveBundleπ_trivialDual_isIso T
  letI : Epi q := hq
  have hq₀ : Epi q₀ := by
    show Epi ((Scheme.Modules.pullbackId T).inv.app D.obj ≫ q)
    have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))
    exact epi_comp' h1 hq
  have hTransport :
      (projectiveBundleIsoRelativeProj ODual).hom ≫
          @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
            T D ODual q₀ hq₀ =
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
          D.property ODual.property q hq ≫
          (projectiveBundleIsoRelativeProj D).hom :=
    projectiveBundleMap_relativeProjMap_transport D ODual q
  have hTau : sTau =
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne L).inv ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
          T D ODual q₀ hq₀ := by
    have h := @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_def
      T D L q₀ hq₀
    exact h
  have hInv : inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
        (projectiveBundleIsoRelativeProj ODual).hom =
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne L).inv := by
    have hcomp : (inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
          (projectiveBundleIsoRelativeProj ODual).hom) ≫
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne L).hom =
        𝟙 T := by
      rw [TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne_hom,
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def]
      show (inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
          (projectiveBundleIsoRelativeProj ODual).hom) ≫
        ((gradedSymmetricAlgebra T).obj ODual).obj.relativeProjToBase = 𝟙 T
      rw [Category.assoc, projectiveBundleIsoRelativeProj_toBase, IsIso.inv_hom_id]
    have h := IsIso.inv_eq_of_hom_inv_id hcomp
    have hcomp2 : (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne L).hom ≫
        (inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
          (projectiveBundleIsoRelativeProj ODual).hom) =
        𝟙 _ := by
      rw [← h]
      exact IsIso.inv_hom_id (f := inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
        (projectiveBundleIsoRelativeProj ODual).hom)
    have h2 := IsIso.eq_inv_of_hom_inv_id hcomp2
    rwa [IsIso.Iso.inv_hom] at h2
  have hPMap : @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
        D.property ODual.property q hq =
      ((projectiveBundleIsoRelativeProj ODual).hom ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
          T D ODual q₀ hq₀) ≫ (projectiveBundleIsoRelativeProj D).inv := by
    have h2 : (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
          D.property ODual.property q hq ≫ (projectiveBundleIsoRelativeProj D).hom) ≫
        (projectiveBundleIsoRelativeProj D).inv =
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
          D.property ODual.property q hq := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hTransport] at h2
    exact h2.symm
  calc s = inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
          D.property ODual.property q hq := rfl
    _ = inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
        (((projectiveBundleIsoRelativeProj ODual).hom ≫
          @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
            T D ODual q₀ hq₀) ≫ (projectiveBundleIsoRelativeProj D).inv) := by
      rw [hPMap]
    _ = ((inv (Scheme.Modules.projectiveBundleπ ODual.obj) ≫
          (projectiveBundleIsoRelativeProj ODual).hom) ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
          T D ODual q₀ hq₀) ≫ (projectiveBundleIsoRelativeProj D).inv := by
      erw [Category.assoc, Category.assoc, Category.assoc]
    _ = ((TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne L).inv ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi
          T D ODual q₀ hq₀) ≫ (projectiveBundleIsoRelativeProj D).inv := by
      rw [hInv]
      rfl
    _ = sTau ≫ (projectiveBundleIsoRelativeProj D).inv := by
      rw [hTau]

end HodgeAtoms.Stack
