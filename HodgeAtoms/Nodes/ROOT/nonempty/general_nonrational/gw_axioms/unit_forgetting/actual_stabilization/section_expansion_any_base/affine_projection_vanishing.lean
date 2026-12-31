module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.Affine
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_relProj_twist

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart of a projective bundle matches the tautological quotient with the linear
coordinates: where the tautological value of a section vanishes, its coordinate vanishes. -/
theorem affineProjectionChart_vanishing {X : Scheme.{u}} [IsAffine X]
    (E : X.Modules) [E.IsQuasicoherent] {M : Type u} [AddCommGroup M] [Module Γ(X, ⊤) M]
    (e : M ≃ₗ[Γ(X, ⊤)] Γ(E, ⊤)) :
    ∃ i : projectiveBundle X E ≅ Proj (SymmetricAlgebra.grading Γ(X, ⊤) M),
      i.hom ≫ Proj.toSpecZero (SymmetricAlgebra.grading Γ(X, ⊤) M) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (SymmetricAlgebra.grading Γ(X, ⊤) M 0))) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom ∧
      ∀ {A : X.Modules} (a : A ⟶ E) (t : Γ(A, ⊤)) (m : M), a.app ⊤ t = e m →
        ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle X E),
          (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback
            (projectiveBundle.projection X E)).map a ≫
              projectiveBundle.universalQuotient X E) = 0 →
          ∀ x : T, i.hom (z x) ∉ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, ⊤) M)
            (SymmetricAlgebra.ι Γ(X, ⊤) M m) := by
  let P : GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) M) → Prop := fun g =>
    letI : GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) M) := g
    ∃ i : projectiveBundle X E ≅ Proj (SymmetricAlgebra.grading Γ(X, ⊤) M),
      i.hom ≫ Proj.toSpecZero (SymmetricAlgebra.grading Γ(X, ⊤) M) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, ⊤) (SymmetricAlgebra.grading Γ(X, ⊤) M 0))) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom ∧
      ∀ {A : X.Modules} (a : A ⟶ E) (t : Γ(A, ⊤)) (m : M), a.app ⊤ t = e m →
        ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle X E),
          (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback
            (projectiveBundle.projection X E)).map a ≫
              projectiveBundle.universalQuotient X E) = 0 →
          ∀ x : T, i.hom (z x) ∉ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, ⊤) M)
            (SymmetricAlgebra.ι Γ(X, ⊤) M m)
  have uniq (a b : GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) M)) : a = b := by
    exact congrArg (fun d : DirectSum.Decomposition (SymmetricAlgebra.grading Γ(X, ⊤) M) =>
      ({ toGradedMonoid := a.toGradedMonoid, toDecomposition := d } :
        GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) M)))
      (Subsingleton.elim a.toDecomposition b.toDecomposition)
  have hP : P (TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M) := by
    have hcomp_apply {S : Scheme.{u}} {M₀ N₀ K₀ : S.Modules} (f : M₀ ⟶ N₀) (g : N₀ ⟶ K₀)
        (U : S.Opens) (x : Γ(M₀, U)) : (f ≫ g).app U x = g.app U (f.app U x) := by
      rw [Scheme.Modules.Hom.comp_app]
      rfl
    have hid_apply {S : Scheme.{u}} {M₀ : S.Modules} (U : S.Opens) (x : Γ(M₀, U)) :
        Scheme.Modules.Hom.app (𝟙 M₀) U x = x := by
      rw [Scheme.Modules.Hom.id_app]
      rfl
    have hLE_top {S Y : Scheme.{u}} (f : Y ⟶ S) (M₀ : S.Modules)
        (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤) (s : Γ(M₀, ⊤)) :
        Scheme.Hom.pullbackSectionsLE f M₀ ⊤ ⊤ h s = f.pullbackSections M₀ ⊤ s := by
      exact Scheme.Hom.pullbackSectionsLE_top (g := f) (M := M₀) s
    let D : QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let N := ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).obj E)
    letI : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) :=
      TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M
    letI : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) :=
      TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) N
    let Asym : GradedQuasicoherentAlgebra X := (gradedSymmetricAlgebra X).obj D
    have hQC : ∀ n, (Asym.obj.X n).IsQuasicoherent :=
      (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff Asym.obj).mp Asym.property
    haveI : ∀ n, (Asym.obj.X n).IsQuasicoherent := hQC
    let Uaff : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
    let Us : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
    let e' : M ≃ₗ[Γ(X, ⊤)]
        ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).obj E) := e
    let fwd : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N →+*ᵍ
        Asym.obj.gradedSectionsGrading (⊤ : X.Opens) :=
      gradedSymmetricAlgebraSectionsGradedHom D (isAffineOpen_top X)
    let inv : Asym.obj.gradedSectionsGrading (⊤ : X.Opens) →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N :=
      gradedSymmetricAlgebraSectionsGradedHomInv D (isAffineOpen_top X)
    have hfg : Function.RightInverse inv fwd := by
      intro x
      change gradedSymmetricAlgebraSectionsGradedHom D (isAffineOpen_top X)
        (gradedSymmetricAlgebraSectionsGradedHomInv D (isAffineOpen_top X) x) = x
      rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_apply,
        TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv_apply]
      exact (gradedSymmetricAlgebraSectionsEquiv D (isAffineOpen_top X)).apply_symm_apply x
    have hgf : Function.LeftInverse inv fwd := by
      intro x
      change gradedSymmetricAlgebraSectionsGradedHomInv D (isAffineOpen_top X)
        (gradedSymmetricAlgebraSectionsGradedHom D (isAffineOpen_top X) x) = x
      rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_apply,
        TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHomInv_apply]
      exact (gradedSymmetricAlgebraSectionsEquiv D (isAffineOpen_top X)).symm_apply_apply x
    let j_fwd : Proj (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≅
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) :=
      Proj.mapIso fwd inv hfg hgf
    let hfwd : HomogeneousIdeal.irrelevant (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≤
        HomogeneousIdeal.map fwd (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective fwd hfg.surjective
    let Fmap : Proj (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) :=
      Proj.map fwd hfwd
    have hjfwd_hom : j_fwd.hom = Fmap := by
      change (Proj.mapIso fwd inv hfg hgf).hom = Fmap
      rw [Proj.mapIso_hom]
    let g : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N :=
      SymmetricAlgebra.gradedMap Γ(X, ⊤) e'.toLinearMap
    let hg : HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) ≤
        HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective g
        (SymmetricAlgebra.gradedMap_surjective Γ(X, ⊤) e'.toLinearMap e'.surjective)
    let Gmap : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) :=
      Proj.map g hg
    let symMap : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) ≅
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) :=
      Proj.symmetricAlgebraMapIso Γ(X, ⊤) e'
    have hsym_hom : symMap.hom = Gmap := by
      change (Proj.symmetricAlgebraMapIso Γ(X, ⊤) e').hom = Gmap
      rw [Proj.symmetricAlgebraMapIso_hom]
    let c : Proj (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ⟶
        projectiveBundle X E :=
      Asym.obj.relativeProjCover.f Us
    haveI hcIso : IsIso c := by
      change IsIso (Asym.obj.relativeProjCover.f ⟨⊤, isAffineOpen_top X⟩)
      exact CategoryTheory.CommMon.isIso_relativeProjCover_f_top Asym.obj
    let cIso : Proj (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≅
        projectiveBundle X E :=
      asIso c
    have hc_hom : cIso.hom = c := rfl
    let iTau : projectiveBundle X E ≅
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) :=
      cIso.symm ≪≫ j_fwd ≪≫ symMap
    have h_i_hom : iTau.hom = cIso.symm.hom ≫ Fmap ≫ symMap.hom := by
      simp only [iTau, Iso.trans_hom, Iso.symm_hom, hjfwd_hom]
    have hUhom : Us.property.isoSpec.hom = (⊤ : X.Opens).ι ≫ X.isoSpec.hom := by
      rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_top, Scheme.isoSpec_hom]
    have hUinv : Us.property.isoSpec.inv ≫ (⊤ : X.Opens).ι = X.isoSpec.inv := by
      apply (cancel_mono X.isoSpec.hom).mp
      calc
        (Us.property.isoSpec.inv ≫ (⊤ : X.Opens).ι) ≫ X.isoSpec.hom
            = Us.property.isoSpec.inv ≫ ((⊤ : X.Opens).ι ≫ X.isoSpec.hom) := by
              rw [Category.assoc]
        _ = Us.property.isoSpec.inv ≫ Us.property.isoSpec.hom := by rw [hUhom]
        _ = 𝟙 _ := Us.property.isoSpec.inv_hom_id
        _ = X.isoSpec.inv ≫ X.isoSpec.hom := by rw [X.isoSpec.inv_hom_id]
    have hrelative_w :
        (Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≫
          Us.property.isoSpec.inv) ≫ (⊤ : X.Opens).ι =
        c ≫ projectiveBundle.projection X E := by
      exact (Asym.obj.isPullback_relativeProjCover Us).w
    have hto : Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) =
        c ≫ projectiveBundle.projection X E ≫ X.isoSpec.hom := by
      have hleft : Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≫
            X.isoSpec.inv = c ≫ projectiveBundle.projection X E := by
        calc
          Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≫ X.isoSpec.inv
              = Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≫
                  (Us.property.isoSpec.inv ≫ (⊤ : X.Opens).ι) := by rw [← hUinv]
          _ = (Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) ≫
                Us.property.isoSpec.inv) ≫ (⊤ : X.Opens).ι := by simp only [Category.assoc]
          _ = c ≫ projectiveBundle.projection X E := hrelative_w
      apply (cancel_mono X.isoSpec.inv).mp
      rw [hleft]
      simp only [Category.assoc, X.isoSpec.hom_inv_id, Category.comp_id]
    have hc_coeff : cIso.symm.hom ≫
          Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom := by
      have hcancel : cIso.symm.hom ≫ c = 𝟙 (projectiveBundle X E) := by
        simpa only [Iso.symm_hom, hc_hom] using cIso.inv_hom_id
      calc
        cIso.symm.hom ≫ Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens))
            = cIso.symm.hom ≫
                (c ≫ projectiveBundle.projection X E ≫ X.isoSpec.hom) := by rw [hto]
        _ = (cIso.symm.hom ≫ c) ≫
                projectiveBundle.projection X E ≫ X.isoSpec.hom := by
              simp only [Category.assoc]
        _ = (𝟙 (projectiveBundle X E)) ≫
                projectiveBundle.projection X E ≫ X.isoSpec.hom := by rw [hcancel]
        _ = projectiveBundle.projection X E ≫ X.isoSpec.hom := by rw [Category.id_comp]
    have hfwd_coeff : Fmap ≫
          Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) =
        Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) := by
      dsimp only [Fmap]
      exact Proj.map_toSpecCoeff
        (𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)
        (ℬ := Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) fwd hfwd
        (gradedSymmetricAlgebraSectionsGradedHom_algebraMap D (isAffineOpen_top X))
    have hsym_proj : symMap.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M =
        TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) N := by
      simpa only [symMap] using
        Proj.symmetricAlgebraMapIso_hom_projToSpec Γ(X, ⊤) e'
    have hi_chart : iTau.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M =
        projectiveBundle.projection X E ≫ X.isoSpec.hom := by
      calc
        iTau.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M
            = (cIso.symm.hom ≫ Fmap ≫ symMap.hom) ≫
                TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M := by rw [h_i_hom]
        _ = cIso.symm.hom ≫ Fmap ≫
                (symMap.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M) := by
              simp only [Category.assoc]
        _ = cIso.symm.hom ≫ Fmap ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) N := by
              rw [hsym_proj]
        _ = cIso.symm.hom ≫
                (Fmap ≫ Proj.toSpecCoeff
                  (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)) := by
              rw [← Proj.toSpecCoeff_homogeneousSubmodule (R := Γ(X, ⊤)) (M := (↑N : Type u))]
        _ = cIso.symm.hom ≫
                Proj.toSpecCoeff (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) := by
              rw [hfwd_coeff]
        _ = projectiveBundle.projection X E ≫ X.isoSpec.hom := hc_coeff
    have hi_chart' : iTau.hom ≫
        Proj.toSpecZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, ⊤)
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M 0))) =
        projectiveBundle.projection X E ≫ X.isoSpec.hom := by
      rw [← TauCeti.SymmetricAlgebra.projToSpec_def]
      exact hi_chart
    refine ⟨iTau, hi_chart', ?_⟩
    intro A a t m h_at T z hz x
    let Mtw := Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M) 1
    let Ntw := Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N) 1
    let Asec := Proj.twistingSheaf (Asym.obj.gradedSectionsGrading (⊤ : X.Opens)) 1
    let Arel : (projectiveBundle X E).Modules := Asym.obj.relativeProjTwistingSheaf 1
    haveI hInvM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
        (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)) Mtw :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun m : M => SymmetricAlgebra.ι Γ(X, ⊤) M m)
        (fun m => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, ⊤) M m)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top Γ(X, ⊤) M (fun m => m)
          (by simp)) 1
    let xM : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M 1 :=
      ⟨SymmetricAlgebra.ι Γ(X, ⊤) M m,
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, ⊤) M m⟩
    let tM : Γ(Mtw, ⊤) :=
      Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)
        (j := 1) rfl ⊤ xM
    have hbasicM : Mtw.nonvanishingLocus tM =
        Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)
          (SymmetricAlgebra.ι Γ(X, ⊤) M m) := by
      have hraw := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
        (𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)
        (fun m : M => SymmetricAlgebra.ι Γ(X, ⊤) M m)
        (fun m => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, ⊤) M m)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top Γ(X, ⊤) M (fun m => m)
          (by simp))
        (n := 1) xM
      simpa only [Mtw, tM, xM, Int.natCast_one] using hraw
    let xN : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N 1 :=
      ⟨SymmetricAlgebra.ι Γ(X, ⊤) N (e m),
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, ⊤) N (e m)⟩
    let tN : Γ(Ntw, ⊤) :=
      Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)
        (j := 1) rfl ⊤ xN
    let a_m : Γ(Asym.obj.X 1, ⊤) :=
      (gradedSymmetricAlgebraXOneIso D).inv.app ⊤ (e m)
    let rA : Asym.obj.gradedSectionsGrading (⊤ : X.Opens) 1 :=
      ⟨DirectSum.of _ 1 a_m,
        CategoryTheory.CommMon.of_mem_gradedSectionsGrading Asym.obj 1 a_m⟩
    let tA : Γ(Asec, ⊤) :=
      Proj.toTwistingSheaf (Asym.obj.gradedSectionsGrading (⊤ : X.Opens))
        (j := 1) rfl ⊤ rA
    let sA : Γ(Arel, ⊤) :=
      (Asym.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app ⊤ a_m
    -- Step 1: the tautological value of e m along Gmap is the twisting section of m.
    have hgx : g (xM : SymmetricAlgebra Γ(X, ⊤) M) =
        (xN : SymmetricAlgebra Γ(X, ⊤) N) := by
      change SymmetricAlgebra.gradedMap Γ(X, ⊤) e'.toLinearMap
          (SymmetricAlgebra.ι Γ(X, ⊤) M m) =
        SymmetricAlgebra.ι Γ(X, ⊤) N (e m)
      rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.map_apply_ι]
      rfl
    have hgx' : (⟨g xM.val, Graded.map_mem g xM.property⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N 1) = xN := by
      apply Subtype.ext
      exact hgx
    haveI hIsoG : IsIso (Proj.pullbackTwistingSheafMap g hg 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap g hg 1
    let d_g : (Scheme.Modules.pullback Gmap).obj Mtw ≅ Ntw :=
      asIso (Proj.pullbackTwistingSheafMap g hg 1)
    have hd_g : d_g.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE Gmap Mtw ⊤ ⊤ le_top tM) = tN := by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      have h1 : d_g.hom.app ⊤ (Gmap.pullbackSections Mtw ⊤ tM) =
          (Proj.pullbackTwistingSheafMap g hg 1).app (Proj.map g hg ⁻¹ᵁ (⊤ : (Proj
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)).Opens))
            ((Proj.map g hg).pullbackSections Mtw ⊤ tM) := rfl
      rw [h1, Proj.pullbackTwistingSheafMap_app_pullbackSections g hg 1 ⊤ tM]
      have hcomap := Proj.comap_toTwistingSheaf (f := g) (hf := hg)
        (U := (⊤ : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)).Opens))
        (V := (⊤ : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)).Opens))
        (hUV := by intro x _; trivial) (j := 1) rfl xM
      dsimp only [tM]
      exact hcomap.trans (by dsimp only [tN]; rw [hgx'])
    -- Step 2: the affine symmetric-algebra comparison sends the twisting section to tA.
    haveI hIsoF : IsIso (Proj.pullbackTwistingSheafMap fwd hfwd 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap fwd hfwd 1
    let d_fwd : (Scheme.Modules.pullback Fmap).obj Ntw ≅ Asec :=
      asIso (Proj.pullbackTwistingSheafMap fwd hfwd 1)
    have hfwd_xN : (⟨fwd xN.val, Graded.map_mem fwd xN.property⟩ :
        Asym.obj.gradedSectionsGrading (⊤ : X.Opens) 1) = rA := by
      apply Subtype.ext
      change gradedSymmetricAlgebraSectionsGradedHom D (isAffineOpen_top X)
          (SymmetricAlgebra.ι Γ(X, ⊤) N (e m)) =
        DirectSum.of (fun n => Γ(Asym.obj.X n, ⊤)) 1 a_m
      rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsGradedHom_apply,
        ← gradedSymmetricAlgebraSectionsEquiv_symm_of_one D Uaff (e m)]
      exact (gradedSymmetricAlgebraSectionsEquiv D (isAffineOpen_top X)).apply_symm_apply
        (DirectSum.of (fun n => Γ(Asym.obj.X n, ⊤)) 1 a_m)
    have hd_fwd : d_fwd.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE Fmap Ntw ⊤ ⊤ le_top tN) = tA := by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      have h1 : d_fwd.hom.app ⊤ (Fmap.pullbackSections Ntw ⊤ tN) =
          (Proj.pullbackTwistingSheafMap fwd hfwd 1).app (Proj.map fwd hfwd ⁻¹ᵁ (⊤ : (Proj
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)).Opens))
            ((Proj.map fwd hfwd).pullbackSections Ntw ⊤ tN) := rfl
      rw [h1, Proj.pullbackTwistingSheafMap_app_pullbackSections fwd hfwd 1 ⊤ tN]
      have hcomap := Proj.comap_toTwistingSheaf (f := fwd) (hf := hfwd)
        (U := (⊤ : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) N)).Opens))
        (V := (⊤ : (Proj (Asym.obj.gradedSectionsGrading (⊤ : X.Opens))).Opens))
        (hUV := by intro x _; trivial) (j := 1) rfl xN
      dsimp only [tN]
      exact hcomap.trans (by dsimp only [tA]; rw [hfwd_xN])
    -- Step 3: the relative-Proj chart identifies the tautological section with sA.
    obtain ⟨α, hα⟩ := HodgeAtoms.tautologicalO1_chart_relProj_twist D Uaff
    have hf_c : cIso.inv = cIso.symm.hom := rfl
    let d_c : (Scheme.Modules.pullback cIso.inv).obj Asec ≅ Arel :=
      (Scheme.Modules.pullback cIso.inv).mapIso α.symm ≪≫
        (Scheme.Modules.pullbackComp cIso.inv cIso.hom).app Arel ≪≫
        (Scheme.Modules.pullbackCongr cIso.inv_hom_id).app Arel ≪≫
        (Scheme.Modules.pullbackId (projectiveBundle X E)).app Arel
    have hαapp : α.hom.app ⊤
        (Scheme.Hom.pullbackSectionsLE c Arel
          (Asym.obj.relativeProjToBase ⁻¹ᵁ Us.toOpens) ⊤ le_top sA) = tA := by
      exact hα a_m
    have hα_symm : α.symm.hom.app ⊤ tA = cIso.hom.pullbackSections Arel ⊤ sA := by
      have hxc : cIso.hom.pullbackSections Arel ⊤ sA =
          Scheme.Hom.pullbackSectionsLE c Arel
            (Asym.obj.relativeProjToBase ⁻¹ᵁ Us.toOpens) ⊤ le_top sA := by
        exact (hLE_top c Arel le_top sA).symm
      have hinj : Function.Injective (α.hom.app ⊤) := by
        haveI : IsIso α.hom := inferInstance
        haveI : IsIso (α.hom.app ⊤) := inferInstance
        exact (ConcreteCategory.bijective_of_isIso (α.hom.app ⊤)).1
      apply hinj
      have hcomp_id : α.hom.app ⊤ (α.symm.hom.app ⊤ tA) = tA := by
        have h := congrArg (fun φ : Asec ⟶ Asec => φ.app ⊤ tA) α.inv_hom_id
        rw [hcomp_apply, hid_apply] at h
        simpa only [Iso.symm_hom] using h
      rw [hcomp_id]
      rw [← hαapp, hxc]
    have hd_c : d_c.hom.app ⊤ (cIso.inv.pullbackSections Asec ⊤ tA) = sA := by
      have hmapA : ((Scheme.Modules.pullback cIso.inv).mapIso α.symm).hom.app ⊤
            (cIso.inv.pullbackSections Asec ⊤ tA) =
          cIso.inv.pullbackSections ((Scheme.Modules.pullback cIso.hom).obj Arel) ⊤
            (α.symm.hom.app ⊤ tA) := by
        rw [show ((Scheme.Modules.pullback cIso.inv).mapIso α.symm).hom =
            (Scheme.Modules.pullback cIso.inv).map α.symm.hom from rfl]
        exact Scheme.Hom.pullbackSections_naturality (g := cIso.inv) (M := Asec) (U := ⊤)
          (f := α.symm.hom) (s := tA)
      have hcomp' : Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackComp cIso.inv cIso.hom).hom.app Arel) ⊤
            (cIso.inv.pullbackSections ((Scheme.Modules.pullback cIso.hom).obj Arel) ⊤
              (cIso.hom.pullbackSections Arel ⊤ sA)) =
          Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA := by
        let e := (Scheme.Modules.pullbackComp cIso.inv cIso.hom).app Arel
        have hc := Scheme.Hom.pullbackSections_comp (g := cIso.hom) (M := Arel) (U := ⊤)
          (f := cIso.inv) sA
        change e.inv.app ⊤ (Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA) =
          cIso.inv.pullbackSections ((Scheme.Modules.pullback cIso.hom).obj Arel) ⊤
            (cIso.hom.pullbackSections Arel ⊤ sA) at hc
        rw [← hc]
        rw [← hcomp_apply]
        change (e.inv ≫ e.hom).app ⊤
          (Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA) =
            Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA
        rw [show e.inv ≫ e.hom = 𝟙 ((Scheme.Modules.pullback (cIso.inv ≫ cIso.hom)).obj Arel)
          from e.inv_hom_id]
        exact hid_apply ⊤ (Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA)
      have hcongr' : Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackCongr cIso.inv_hom_id).hom.app Arel) ⊤
            (Scheme.Hom.pullbackSections (cIso.inv ≫ cIso.hom) Arel ⊤ sA) =
          Scheme.Hom.pullbackSections (𝟙 (projectiveBundle X E)) Arel ⊤ sA := by
        have h := Scheme.Hom.pullbackSectionsLE_congr (g := cIso.inv ≫ cIso.hom) (M := Arel)
          (U := ⊤) (V := ⊤) (hV := le_top) (g' := 𝟙 (projectiveBundle X E))
          (h := cIso.inv_hom_id) (s := sA)
        rw [hLE_top (cIso.inv ≫ cIso.hom) Arel le_top sA,
          hLE_top (𝟙 (projectiveBundle X E)) Arel le_top sA] at h
        exact h
      have hid' : Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackId (projectiveBundle X E)).hom.app Arel) ⊤
            (Scheme.Hom.pullbackSections (𝟙 (projectiveBundle X E)) Arel ⊤ sA) = sA := by
        exact Scheme.Hom.pullbackSections_id (M := Arel) (U := ⊤) sA
      change Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackId (projectiveBundle X E)).hom.app Arel) ⊤
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackCongr cIso.inv_hom_id).hom.app Arel) ⊤
            (Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackComp cIso.inv cIso.hom).hom.app Arel) ⊤
              (Scheme.Modules.Hom.app
                (((Scheme.Modules.pullback cIso.inv).mapIso α.symm).hom) ⊤
                (cIso.inv.pullbackSections Asec ⊤ tA)))) = sA
      rw [hmapA, hα_symm, hcomp', hcongr', hid']
    -- Step 4: compose the three comparisons.
    obtain ⟨e1, he1⟩ := Scheme.Hom.exists_pullbackIso_comp_of_pullback
      (g := Gmap) (M := Mtw) (U := ⊤) (V := ⊤) (hV := le_top)
      (f := Fmap) (N := Ntw) (d := d_g)
      (ι := Unit) (t := fun _ : Unit => tM) (s := fun _ : Unit => tN)
      (hd := fun _ : Unit => hd_g) (W := ⊤) (hW := le_top)
    have he1' : e1.hom.app ⊤ ((Fmap ≫ Gmap).pullbackSections Mtw ⊤ tM) =
        Fmap.pullbackSections Ntw ⊤ tN := by
      have h := he1 ()
      rw [hLE_top (Fmap ≫ Gmap) Mtw le_top tM, hLE_top Fmap Ntw le_top tN] at h
      exact h
    have hd_fwd' : d_fwd.hom.app ⊤ (Fmap.pullbackSections Ntw ⊤ tN) = tA := by
      have h := hd_fwd
      rw [hLE_top Fmap Ntw le_top tN] at h
      exact h
    let d2 : (Scheme.Modules.pullback (Fmap ≫ Gmap)).obj Mtw ≅ Asec := e1 ≪≫ d_fwd
    have hd2 : d2.hom.app ⊤ ((Fmap ≫ Gmap).pullbackSections Mtw ⊤ tM) = tA := by
      change (e1.hom ≫ d_fwd.hom).app ⊤
        ((Fmap ≫ Gmap).pullbackSections Mtw ⊤ tM) = tA
      rw [hcomp_apply, he1', hd_fwd']
    have h_i_hom' : iTau.hom = cIso.inv ≫ (Fmap ≫ Gmap) := by
      rw [h_i_hom, hsym_hom, Iso.symm_hom]
    obtain ⟨e3, he3⟩ := Scheme.Hom.exists_pullbackIso_comp_of_pullback
      (g := Fmap ≫ Gmap) (M := Mtw) (U := ⊤) (V := ⊤) (hV := le_top)
      (f := cIso.inv) (N := Asec) (d := d2)
      (ι := Unit) (t := fun _ : Unit => tM) (s := fun _ : Unit => tA)
      (hd := fun _ : Unit => by
        rw [hLE_top (Fmap ≫ Gmap) Mtw le_top tM]
        exact hd2) (W := ⊤) (hW := le_top)
    have he3' : e3.hom.app ⊤ ((cIso.inv ≫ (Fmap ≫ Gmap)).pullbackSections Mtw ⊤ tM) =
        cIso.inv.pullbackSections Asec ⊤ tA := by
      have h := he3 ()
      rw [hLE_top (cIso.inv ≫ (Fmap ≫ Gmap)) Mtw le_top tM,
        hLE_top cIso.inv Asec le_top tA] at h
      exact h
    let e3' : (Scheme.Modules.pullback iTau.hom).obj Mtw ≅
        (Scheme.Modules.pullback cIso.inv).obj Asec :=
      (Scheme.Modules.pullbackCongr h_i_hom').app Mtw ≪≫ e3
    have hcongr3 : ((Scheme.Modules.pullbackCongr h_i_hom').app Mtw).hom.app ⊤
          (iTau.hom.pullbackSections Mtw ⊤ tM) =
        (cIso.inv ≫ (Fmap ≫ Gmap)).pullbackSections Mtw ⊤ tM := by
      have h := Scheme.Hom.pullbackSectionsLE_congr (g := iTau.hom) (M := Mtw) (U := ⊤)
        (V := ⊤) (hV := le_top) (g' := cIso.inv ≫ (Fmap ≫ Gmap)) (h := h_i_hom') (s := tM)
      rw [hLE_top iTau.hom Mtw le_top tM,
        hLE_top (cIso.inv ≫ (Fmap ≫ Gmap)) Mtw le_top tM] at h
      simpa only [Iso.app_hom] using h
    have he3'' : e3'.hom.app ⊤ (iTau.hom.pullbackSections Mtw ⊤ tM) =
        cIso.inv.pullbackSections Asec ⊤ tA := by
      have h1 : e3'.hom =
          ((Scheme.Modules.pullbackCongr h_i_hom').app Mtw).hom ≫ e3.hom := by
        dsimp only [e3']
        rfl
      calc
        e3'.hom.app ⊤ (iTau.hom.pullbackSections Mtw ⊤ tM)
            = e3.hom.app ⊤
                (((Scheme.Modules.pullbackCongr h_i_hom').app Mtw).hom.app ⊤
                  (iTau.hom.pullbackSections Mtw ⊤ tM)) := by
              rw [h1, hcomp_apply]
        _ = e3.hom.app ⊤
              ((cIso.inv ≫ (Fmap ≫ Gmap)).pullbackSections Mtw ⊤ tM) := by
              exact congrArg (fun s => e3.hom.app ⊤ s) hcongr3
        _ = cIso.inv.pullbackSections Asec ⊤ tA := he3'
    let Φ : (Scheme.Modules.pullback iTau.hom).obj Mtw ≅ Arel := e3' ≪≫ d_c
    have hΦ : Φ.hom.app ⊤ (iTau.hom.pullbackSections Mtw ⊤ tM) = sA := by
      have h1 : Φ.hom = e3'.hom ≫ d_c.hom := by
        dsimp only [Φ]
        rfl
      calc
        Φ.hom.app ⊤ (iTau.hom.pullbackSections Mtw ⊤ tM)
            = d_c.hom.app ⊤ (e3'.hom.app ⊤ (iTau.hom.pullbackSections Mtw ⊤ tM)) := by
              rw [h1, hcomp_apply]
        _ = d_c.hom.app ⊤ (cIso.inv.pullbackSections Asec ⊤ tA) := by
              exact congrArg (fun s => d_c.hom.app ⊤ s) he3''
        _ = sA := hd_c
    -- Step 5: pull the vanishing back along z.
    have hsecA : sA = ((Scheme.Modules.pullback (projectiveBundle.projection X E)).map a ≫
        projectiveBundle.universalQuotient X E).app ⊤
          ((projectiveBundle.projection X E).pullbackSections A ⊤ t) := by
      let π := projectiveBundle.projection X E
      have huq : (projectiveBundle.universalQuotient X E).app ⊤
          (π.pullbackSections E ⊤ (e m)) = sA := by
        simpa only [Scheme.Hom.preimage_top, sA, a_m] using
          (projectiveBundle.universalQuotient_app_pullbackSections X E ⊤ (e m))
      calc
        sA = (projectiveBundle.universalQuotient X E).app ⊤
              (π.pullbackSections E ⊤ (e m)) := huq.symm
        _ = (projectiveBundle.universalQuotient X E).app ⊤
              (π.pullbackSections E ⊤ (a.app ⊤ t)) := by rw [h_at]
        _ = (projectiveBundle.universalQuotient X E).app ⊤
              (((Scheme.Modules.pullback π).map a).app ⊤ (π.pullbackSections A ⊤ t)) := by
              have hnat := Scheme.Hom.pullbackSectionsLE_naturality (g := π) (M := A)
                (U := ⊤) (V := ⊤) (hV := le_top) a t
              rw [hLE_top π A le_top t,
                hLE_top π E le_top (a.app ⊤ t)] at hnat
              exact congrArg (fun s => (projectiveBundle.universalQuotient X E).app ⊤ s)
                hnat.symm
        _ = ((Scheme.Modules.pullback π).map a ≫
              projectiveBundle.universalQuotient X E).app ⊤
              (π.pullbackSections A ⊤ t) := by
              exact (hcomp_apply ((Scheme.Modules.pullback π).map a)
                (projectiveBundle.universalQuotient X E) ⊤
                (π.pullbackSections A ⊤ t)).symm
    have hz_sA : z.pullbackSections Arel ⊤ sA = 0 := by
      rw [hsecA]
      let qA : (Scheme.Modules.pullback (projectiveBundle.projection X E)).obj A ⟶ Arel :=
        (Scheme.Modules.pullback (projectiveBundle.projection X E)).map a ≫
          projectiveBundle.universalQuotient X E
      have hnat := Scheme.Hom.pullbackSections_naturality (g := z)
        (M := (Scheme.Modules.pullback (projectiveBundle.projection X E)).obj A)
        (U := ⊤) (f := qA)
        (s := (projectiveBundle.projection X E).pullbackSections A ⊤ t)
      change z.pullbackSections Arel ⊤ (qA.app ⊤
        ((projectiveBundle.projection X E).pullbackSections A ⊤ t)) = 0
      rw [← hnat]
      have hzq : (Scheme.Modules.pullback z).map qA = 0 := hz
      rw [hzq, Scheme.Modules.Hom.zero_app]
      rfl
    have hzσ : z.pullbackSections ((Scheme.Modules.pullback iTau.hom).obj Mtw) ⊤
        (iTau.hom.pullbackSections Mtw ⊤ tM) = 0 := by
      have hnat := Scheme.Hom.pullbackSections_naturality (g := z)
        (M := (Scheme.Modules.pullback iTau.hom).obj Mtw) (U := ⊤) (f := Φ.hom)
        (s := iTau.hom.pullbackSections Mtw ⊤ tM)
      rw [hΦ, hz_sA] at hnat
      haveI hiso_map : IsIso ((Scheme.Modules.pullback z).map Φ.hom) :=
        Functor.map_isIso (Scheme.Modules.pullback z) Φ.hom
      haveI hiso_app : IsIso (((Scheme.Modules.pullback z).map Φ.hom).app ⊤) :=
        (Scheme.Modules.Hom.isIso_iff_isIso_app).mp hiso_map ⊤
      have hbij := ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback z).map Φ.hom).app ⊤)
      have h0 : ((Scheme.Modules.pullback z).map Φ.hom).app ⊤
          (z.pullbackSections ((Scheme.Modules.pullback iTau.hom).obj Mtw) ⊤
            (iTau.hom.pullbackSections Mtw ⊤ tM)) = 0 := by
        simpa using hnat
      exact hbij.1 (by
        rw [h0, map_zero])
    have hzs : (z ≫ iTau.hom).pullbackSections Mtw ⊤ tM = 0 := by
      have hcomp := Scheme.Hom.pullbackSections_comp (g := iTau.hom) (M := Mtw) (U := ⊤)
        (f := z) tM
      have hzσ' : z.pullbackSections ((Scheme.Modules.pullback iTau.hom).obj Mtw)
          (iTau.hom ⁻¹ᵁ ⊤) (iTau.hom.pullbackSections Mtw ⊤ tM) = 0 := by
        simpa only [Scheme.Hom.preimage_top] using hzσ
      rw [hzσ'] at hcomp
      have hcomp0 : ((Scheme.Modules.pullbackComp z iTau.hom).inv.app Mtw).app ⊤
          ((z ≫ iTau.hom).pullbackSections Mtw ⊤ tM) = 0 := by
        simpa only [Scheme.Hom.preimage_top] using hcomp
      haveI hiso_inv : IsIso ((Scheme.Modules.pullbackComp z iTau.hom).inv.app Mtw) :=
        inferInstance
      haveI hiso_inv_app :
          IsIso (((Scheme.Modules.pullbackComp z iTau.hom).inv.app Mtw).app ⊤) :=
        (Scheme.Modules.Hom.isIso_iff_isIso_app).mp hiso_inv ⊤
      have hbij := ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackComp z iTau.hom).inv.app Mtw).app ⊤)
      exact hbij.1 (by
        rw [hcomp0, map_zero])
    have hpre : (z ≫ iTau.hom) ⁻¹ᵁ Mtw.nonvanishingLocus tM = ⊥ := by
      rw [← Scheme.Hom.nonvanishingLocus_pullbackSections (g := z ≫ iTau.hom)
        (M := Mtw) (U := ⊤) tM]
      rw [hzs]
      exact AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_zero
        (M := (Scheme.Modules.pullback (z ≫ iTau.hom)).obj Mtw) (U := ⊤)
    change iTau.hom (z x) ∉ Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M)
      (SymmetricAlgebra.ι Γ(X, ⊤) M m)
    rw [← hbasicM]
    intro hx
    have hxpre : x ∈ (z ≫ iTau.hom) ⁻¹ᵁ Mtw.nonvanishingLocus tM := hx
    rw [hpre] at hxpre
    exact hxpre
  exact (congrArg P (uniq (TauCeti.SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M)
    (SymmetricAlgebra.gradedAlgebra Γ(X, ⊤) M))).mp hP

end HodgeAtoms.Stack
