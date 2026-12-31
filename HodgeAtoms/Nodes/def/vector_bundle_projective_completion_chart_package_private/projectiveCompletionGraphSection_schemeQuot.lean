module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeSection
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeSection_eq
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot_pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pulling the universal degree-one quotient `π^* F^∨ ⟶ 𝒪(1)` on `P(F^∨)` back along the
section `s : T ⟶ P(F^∨)` induced by an epimorphism `q : F^∨ ⟶ 𝒪_T^∨` gives, after the canonical
identifications `s^* π^* ≅ id^*`, the map `q` followed by an isomorphism `𝒪_T^∨ ≅ s^* 𝒪(1)`. -/
@[blueprint "projectiveCompletionGraphSection_schemeQuot"]
theorem projectiveCompletionGraphSection_schemeQuot
    {T : Scheme.{u}} (F : FiniteLocallyFreeSheaf T)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    let πD := @Scheme.Modules.projectiveBundleπ T D.obj D.property
    let s : T ⟶ Scheme.Modules.projectiveBundle D.obj :=
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
        (projectiveBundleπ_trivialDual_isIso T) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
          D.obj ODual.obj D.property ODual.property q hq
    ∃ (hs : s ≫ πD = 𝟙 T)
      (ψ : ODual.obj ≅ (Scheme.Modules.pullback s).obj (schemeTautologicalO1 D).obj),
      (Scheme.Modules.pullbackId T).inv.app D.obj ≫ q ≫ ψ.hom =
        (Scheme.Modules.pullbackId T).inv.app F.dual.obj ≫
          ((Scheme.Modules.pullbackComp s πD) ≪≫ Scheme.Modules.pullbackCongr hs).inv.app
            F.dual.obj ≫
          (Scheme.Modules.pullback s).map (schemeDegreeOneQuotient F) := by
  classical
  let D : QuasicoherentSheaf T := dualQuasicoherent F
  let ODual : QuasicoherentSheaf T := dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
  let πD := @Scheme.Modules.projectiveBundleπ T D.obj D.property
  let πO := @Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property
  haveI : IsIso πO := projectiveBundleπ_trivialDual_isIso T
  let pbM := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj ODual.obj
    D.property ODual.property q hq
  let s : T ⟶ Scheme.Modules.projectiveBundle D.obj := inv πO ≫ pbM
  let q₀ : D.obj ⟶ ODual.obj := (Scheme.Modules.pullbackId T).inv.app D.obj ≫ q
  haveI : Epi q₀ := epi_comp'
    (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))) hq
  let eD := projectiveBundleIsoRelativeProj D
  let eO := projectiveBundleIsoRelativeProj ODual
  have hs : s ≫ πD = 𝟙 T := projectiveCompletionGraphSection_schemeSection F q hq
  have hODinv : SheafOfModules.isInvertible T ODual.obj := by
    have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).obj = ODual.obj := by
      simp only [ODual, dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]; rfl
    rw [← hobj]
    exact (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).property
  let L : InvertibleSheaf T := ⟨ODual.obj, hODinv⟩
  let sTau := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
    L q₀
  have hs_eq : s = sTau ≫ eD.inv := projectiveCompletionGraphSection_schemeSection_eq F q hq
  let iso_mid : (Scheme.Modules.pullback eD.inv).obj (schemeTautologicalO1 D).obj ≅
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
        T D.obj 1).obj :=
    (Scheme.Modules.pullback eD.inv).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj eD.hom
          ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
            ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
              (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩)) ≪≫
      (((Scheme.Modules.pullbackComp eD.inv eD.hom) ≪≫
        Scheme.Modules.pullbackCongr (Iso.inv_hom_id eD) ≪≫
          Scheme.Modules.pullbackId _).app _) ≪≫
      (eqToIso (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf_obj
        T D.obj 1)).symm
  let iso1 : (Scheme.Modules.pullback s).obj (schemeTautologicalO1 D).obj ≅
      (Scheme.Modules.pullback sTau).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
          T D.obj 1).obj :=
    (Scheme.Modules.pullbackCongr hs_eq).app _ ≪≫
      (Scheme.Modules.pullbackComp sTau eD.inv).symm.app _ ≪≫
        (Scheme.Modules.pullback sTau).mapIso iso_mid
  let ψ : ODual.obj ≅ (Scheme.Modules.pullback s).obj (schemeTautologicalO1 D).obj :=
    (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso
      L q₀).symm ≪≫ iso1.symm
  refine ⟨hs, ψ, ?_⟩
  have hTau := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullback_universalQuotient_sectionOfQuotient L q₀
  have hψ : ψ.hom ≫ iso1.hom =
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso
        L q₀).inv := by
    show ((TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso
        L q₀).symm ≪≫ iso1.symm).hom ≫ iso1.hom = _
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hL : ((Scheme.Modules.pullbackId T).inv.app D.obj ≫ q) ≫ ψ.hom ≫ iso1.hom =
      (Scheme.Modules.pullbackCompIsoId
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection L q₀)).inv.app D.obj ≫
        (Scheme.Modules.pullback sTau).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            T D.obj) := by
    have h1 : q₀ ≫
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso L q₀).inv =
        (Scheme.Modules.pullbackCompIsoId
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection L q₀)).inv.app D.obj ≫
          (Scheme.Modules.pullback sTau).map
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
              T D.obj) := by
      exact (congrArg (· ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso L q₀).inv) hTau.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((Scheme.Modules.pullbackCompIsoId (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection L q₀)).inv.app D.obj ≫ ·) (Category.assoc _ _ _)).trans
            (congrArg ((Scheme.Modules.pullbackCompIsoId (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection L q₀)).inv.app D.obj ≫ ·)
              ((congrArg ((Scheme.Modules.pullback sTau).map (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T D.obj) ≫ ·) (Iso.hom_inv_id (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotientTwistIso L q₀))).trans (Category.comp_id ((Scheme.Modules.pullback sTau).map (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T D.obj)))))))
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Scheme.Modules.pullbackId T).inv.app D.obj ≫ q ≫ ·) hψ).trans h1)
  have hR := projectiveCompletionGraphSection_schemeQuot_pullback F q hq hs hs_eq
  apply (cancel_mono iso1.hom).mp
  exact hL.trans hR.symm

end HodgeAtoms.Stack
