module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.isProjChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorPow_iterated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.RelativeProj.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

instance isOpenImmersion_awayι_comp_relativeProjCover_f {Y : Scheme}
    (A₀ : QuasiCoherentGradedAlgebra Y) (W : Y.affineOpens) {d : ℕ} (hd : 0 < d)
    (s : A₀.obj.gradedSectionsGrading W.1 d) :
    IsOpenImmersion (Proj.awayι (A₀.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
      A₀.obj.relativeProjCover.f ⟨W.1, W.2⟩) :=
  @IsOpenImmersion.comp _ _ _ _ _ inferInstance
    (CategoryTheory.CommMon.isOpenImmersion_relativeProjCover_f A₀.obj ⟨W.1, W.2⟩)

/-- The preimage of a chart open under a chart morphism is the corresponding
nonvanishing locus: for `i = (W, d, s)` and `k = (W', e, t)`,
`F i ⁻¹ᵁ (range of the chart inclusion of `t`) = U i ⊓ U k` inside `U i`. The inclusion
`⊇` is agreement on overlaps; `⊆` is the chart computation over a common basic open. -/
theorem chartFamily_preimage
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : AlgebraicGeometry.IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
    (sectionMap_res : ∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
      (s : A.obj.gradedSectionsGrading W'.1 d),
      let pX : X ⟶ Y := p.left
      sectionMap W d
        ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
        (TauCeti.tensorPow lineBundle.obj d).presheaf.map
          (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
          (sectionMap W' d s))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (F : ∀ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d),
      ((TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
        (sectionMap i.1 i.2.1 i.2.2.2)).toScheme ⟶ A.obj.relativeProj)
    (hF : ∀ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d),
      IsProjChart p.left lineBundle A sectionMap i.1 i.2.1 i.2.2.1 i.2.2.2 (F i))
    (i k : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d) :
    F i ⁻¹ᵁ (Proj.awayι (A.obj.gradedSectionsGrading k.1.1) k.2.2.2.1 k.2.2.2.2 k.2.2.1 ≫
        A.obj.relativeProjCover.f ⟨k.1.1, k.1.2⟩).opensRange =
      ((TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
          (sectionMap i.1 i.2.1 i.2.2.2)).ι ⁻¹ᵁ
        (TauCeti.tensorPow lineBundle.obj k.2.1).nonvanishingLocus
          (sectionMap k.1 k.2.1 k.2.2.2) := by
  classical
  obtain ⟨W, d, hd, s⟩ := i
  obtain ⟨W', e, he, t⟩ := k
  have hagree := chartFamily_agree x y p isProper_p lineBundle A sectionMap
    sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul F hF
    ⟨W, d, hd, s⟩ ⟨W', e, he, t⟩
  ext ⟨z, hz⟩
  constructor
  · -- `⊆`: the hard direction, by the chart computation over a common basic open.
    intro hmem
    obtain ⟨w, hw⟩ := Scheme.Hom.mem_opensRange.mp hmem
    have hzW : z ∈ p.left ⁻¹ᵁ W.1 :=
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le _ hz
    have hpW' : p.left z ∈ W'.1 := by
      have hcomp := IsProjChart.comp_base x y p lineBundle A sectionMap sectionMap_one
        sectionMap_mul W d hd s _ (hF ⟨W, d, hd, s⟩)
      have hpt : A.obj.relativeProjToBase (F ⟨W, d, hd, s⟩ ⟨z, hz⟩) = p.left z := by
        calc A.obj.relativeProjToBase (F ⟨W, d, hd, s⟩ ⟨z, hz⟩)
            = (F ⟨W, d, hd, s⟩ ≫ A.obj.relativeProjToBase) ⟨z, hz⟩ :=
              (Scheme.Hom.comp_apply _ _ _).symm
          _ = (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                (sectionMap W d s)).ι ≫ p.left) ⟨z, hz⟩ := by rw [hcomp]
          _ = p.left z := Scheme.Hom.comp_apply _ _ _
      have h3 : ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
            A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ ≫ A.obj.relativeProjToBase) w) =
          p.left z := by
        rw [← hpt, ← hw]
        exact Scheme.Hom.comp_apply _ _ _
      have hmemW' : ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
            A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ ≫ A.obj.relativeProjToBase) w) ∈
          W'.1 := by
        have e1 : ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
              A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ ≫ A.obj.relativeProjToBase) w) =
            W'.2.fromSpec (Proj.toSpecCoeff (A.obj.gradedSectionsGrading W'.1)
              ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he) w)) :=
          calc ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
                A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ ≫ A.obj.relativeProjToBase) w)
              = ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
                  (Proj.toSpecCoeff (A.obj.gradedSectionsGrading W'.1) ≫
                    W'.2.fromSpec)) w) :=
                congrArg (fun ψ : (Spec (CommRingCat.of
                      (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W'.1)
                        t.1)) ⟶ Y) => ψ w)
                  (congrArg (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫ ·)
                    (CommMon.relativeProjCover_f_relativeProjToBase A.obj ⟨W'.1, W'.2⟩))
            _ = W'.2.fromSpec (Proj.toSpecCoeff (A.obj.gradedSectionsGrading W'.1)
                  ((Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he) w)) :=
                (Scheme.Hom.comp_apply _ _ _).trans (Scheme.Hom.comp_apply _ _ _)
        rw [e1]
        exact AlgebraicGeometry.IsAffineOpen.fromSpec_mem W'.2 _
      rw [h3] at hmemW'
      exact hmemW'
    obtain ⟨W'', gW, gW', hyW'', hW''W, hW''W', hfW, hfW'⟩ :=
      exists_common_basicOpen ⟨hzW, hpW'⟩
    let s'' : A.obj.gradedSectionsGrading W''.1 d :=
      ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W) s.1,
        (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W)).map_mem s.2⟩
    let t'' : A.obj.gradedSectionsGrading W''.1 e :=
      ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W') t.1,
        (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W')).map_mem t.2⟩
    have hNLs'' : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W'' d s'') =
        p.left ⁻¹ᵁ W''.1 ⊓
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) := by
      rw [sectionMap_res hW''W d s]
      exact nonvanishingLocus_map _ _
    have hNLt'' : (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
          (sectionMap W'' e t'') =
        p.left ⁻¹ᵁ W''.1 ⊓
          (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) := by
      rw [sectionMap_res hW''W' e t]
      exact nonvanishingLocus_map _ _
    have hle_s'' : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W'' d s'') ≤
        (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) :=
      hNLs''.le.trans inf_le_right
    have hle_t'' : (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
          (sectionMap W'' e t'') ≤
        (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) :=
      hNLt''.le.trans inf_le_right
    have hz_s'' : z ∈ (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W'' d s'') := by
      rw [hNLs'']
      exact ⟨hyW'', hz⟩
    have hpt_s : F ⟨W'', d, hd, s''⟩ ⟨z, hz_s''⟩ = F ⟨W, d, hd, s⟩ ⟨z, hz⟩ := by
      have hres := IsProjChart.res x y p isProper_p lineBundle A sectionMap
        sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul
        W'' W hW''W gW hfW d hd s _ _ (hF ⟨W, d, hd, s⟩) (hF ⟨W'', d, hd, s''⟩) hle_s''
      calc F ⟨W'', d, hd, s''⟩ ⟨z, hz_s''⟩
          = (X.homOfLE hle_s'' ≫ F ⟨W, d, hd, s⟩) ⟨z, hz_s''⟩ := by rw [hres]
        _ = F ⟨W, d, hd, s⟩ ⟨z, hz⟩ :=
            (Scheme.Hom.comp_apply _ _ _).trans
              (congrArg (⇑(F ⟨W, d, hd, s⟩)) (Scheme.homOfLE_apply' hle_s'' z hz_s''))
    obtain ⟨φring'', φ'', hφ'', hφring'', hF''eq⟩ :=
      (hF ⟨W'', d, hd, s''⟩).spec p.left lineBundle A sectionMap W'' d hd s'' _
    have hq : A.obj.relativeProjCover.f ⟨W''.1, W''.2⟩
          (Proj.awayι (A.obj.gradedSectionsGrading W''.1) s''.1 s''.2 hd
            (φ'' ⟨z, hz_s''⟩)) =
        F ⟨W, d, hd, s⟩ ⟨z, hz⟩ := by
      rw [← hpt_s, hF''eq]
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans
        (Scheme.Hom.comp_apply _ _ _).symm
    -- The Proj-over-`W''` point lies in the basic open of `t''`.
    have hf_irr : HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading W''.1) ≤
          (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading W'.1)).map
            (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W')) := by
      let W''_site : Y.AffineZariskiSite := ⟨W''.1, W''.2⟩
      let W'_site : Y.AffineZariskiSite := ⟨W'.1, W'.2⟩
      have hi : W''_site ⟶ W'_site :=
        homOfLE (show W''_site ≤ W'_site from ⟨gW', hfW'.symm⟩)
      have h0 := CommMon.irrelevant_le_map_restrictGradedSections_toOpensFunctor
        (A := A.obj) hi
      have hmap_eq : (Scheme.AffineZariskiSite.toOpensFunctor Y).map hi =
          homOfLE hW''W' := Subsingleton.elim _ _
      rw [hmap_eq] at h0
      exact h0
    have hglue : Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W'))
          hf_irr ≫ A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ =
        A.obj.relativeProjCover.f ⟨W''.1, W''.2⟩ := by
      let W''_site : Y.AffineZariskiSite := ⟨W''.1, W''.2⟩
      let W'_site : Y.AffineZariskiSite := ⟨W'.1, W'.2⟩
      have hi : W''_site ⟶ W'_site :=
        homOfLE (show W''_site ≤ W'_site from ⟨gW', hfW'.symm⟩)
      have h0 := CommMon.relativeProjGluingData_functor_map_comp_relativeProjCover_f
        (A := A.obj) (i := hi)
      have hmap_eq : (Scheme.AffineZariskiSite.toOpensFunctor Y).map hi =
          homOfLE hW''W' := Subsingleton.elim _ _
      rw [CommMon.relativeProjGluingData_functor_map, hmap_eq] at h0
      exact h0
    have hmapq : Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W'))
          hf_irr (Proj.awayι (A.obj.gradedSectionsGrading W''.1) s''.1 s''.2 hd
            (φ'' ⟨z, hz_s''⟩)) ∈
        Proj.basicOpen (A.obj.gradedSectionsGrading W'.1) t.1 := by
      rw [← Proj.opensRange_awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he]
      refine ⟨w, ?_⟩
      haveI : IsOpenImmersion (A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) :=
        CategoryTheory.CommMon.isOpenImmersion_relativeProjCover_f A.obj ⟨W'.1, W'.2⟩
      apply (A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩).isOpenEmbedding.injective
      calc A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩
            (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he w)
          = F ⟨W, d, hd, s⟩ ⟨z, hz⟩ := by
            simp only [← Scheme.Hom.comp_apply]
            exact hw
        _ = A.obj.relativeProjCover.f ⟨W''.1, W''.2⟩
              (Proj.awayι (A.obj.gradedSectionsGrading W''.1) s''.1 s''.2 hd
                (φ'' ⟨z, hz_s''⟩)) := hq.symm
        _ = A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩
              (Proj.map (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W'))
                hf_irr (Proj.awayι (A.obj.gradedSectionsGrading W''.1) s''.1 s''.2 hd
                  (φ'' ⟨z, hz_s''⟩))) := by
            rw [← hglue]
            exact Scheme.Hom.comp_apply _ _ _
    have ha_mem : φ'' ⟨z, hz_s''⟩ ∈ PrimeSpectrum.basicOpen
        (HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2) := by
      rw [← Proj.awayι_preimage_basicOpen (f_deg := s''.2) (hm := hd) (g_deg := t''.2) (hm' := he)]
      exact hmapq
    have hzbas : z ∈ X.basicOpen (φring''
        (HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2)) := by
      have h1 : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W'' d s'')).toSpecΓ ⟨z, hz_s''⟩ ∈
          PrimeSpectrum.basicOpen (φring''
            (HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2)) := by
        have h2 : φ'' ⟨z, hz_s''⟩ ∈ PrimeSpectrum.basicOpen
            (HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2) := ha_mem
        rw [hφ''] at h2
        have ecomp : (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W'' d s'')).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom φring'')) ⟨z, hz_s''⟩ =
          Spec.map (CommRingCat.ofHom φring'')
            (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W'' d s'')).toSpecΓ ⟨z, hz_s''⟩) :=
          Scheme.Hom.comp_apply _ _ _
        rw [ecomp] at h2
        have h2' : HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2 ∉
            (Spec.map (CommRingCat.ofHom φring'')
              (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                (sectionMap W'' d s'')).toSpecΓ ⟨z, hz_s''⟩)).asIdeal :=
          (PrimeSpectrum.mem_basicOpen _ _).mp h2
        apply (PrimeSpectrum.mem_basicOpen _ _).mpr
        have hcomap : (Spec.map (CommRingCat.ofHom φring'')
              (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                (sectionMap W'' d s'')).toSpecΓ ⟨z, hz_s''⟩)).asIdeal =
            Ideal.comap φring''
              ((((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                (sectionMap W'' d s'')).toSpecΓ ⟨z, hz_s''⟩).asIdeal) :=
          PrimeSpectrum.comap_asIdeal φring'' _
        rw [hcomap] at h2'
        simpa [Ideal.mem_comap] using h2'
      have h3 : (⟨z, hz_s''⟩ :
            ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W'' d s'')).toScheme) ∈
          ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W'' d s'')).toSpecΓ ⁻¹ᵁ
            PrimeSpectrum.basicOpen (φring''
              (HomogeneousLocalization.Away.isLocalizationElem s''.2 t''.2)) := h1
      rw [Scheme.Opens.toSpecΓ_preimage_basicOpen] at h3
      exact h3
    -- Nonvanishing loci of the rescaled power sections.
    have hnat : ∀ {M N : X.Modules} (ψ : M ⟶ N) (u : Γ(M, p.left ⁻¹ᵁ W''.1)),
        N.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W'' d s''))).op (ψ.app (p.left ⁻¹ᵁ W''.1) u) =
          ψ.app ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W'' d s''))
            (M.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W'' d s''))).op u) := by
      intro M N ψ u
      have h := congrArg (fun θ => θ.hom u)
        (ψ.mapPresheaf.naturality (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W'' d s''))).op)
      simpa [Hom.app_apply] using h.symm
    have hloc_pow : ∀ (m : ℕ) (a : A.obj.gradedSectionsGrading W''.1 m) (k : ℕ)
        (hk : 0 < k),
        (TauCeti.tensorPow lineBundle.obj (k * m)).nonvanishingLocus
            ((TauCeti.tensorPow lineBundle.obj (k * m)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W'' d s''))).op
              (sectionMap W'' (k * m) ⟨a.1 ^ k, SetLike.pow_mem_graded k a.2⟩)) =
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W'' d s'') ⊓
            (TauCeti.tensorPow lineBundle.obj m).nonvanishingLocus (sectionMap W'' m a) := by
      intro m a k hk
      obtain ⟨iso, hiso⟩ := exists_tensorPow_tensorPow_iso_sectionMap_pow x y p
        lineBundle A sectionMap sectionMap_one sectionMap_mul W'' m a k
      rw [← hiso, hnat iso.hom (tensorPowSection (sectionMap W'' m a) k),
        Scheme.Modules.nonvanishingLocus_hom_app, nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_tensorPowSection _ hk]
    have hloc_t : (TauCeti.tensorPow lineBundle.obj (e * d)).nonvanishingLocus
          ((TauCeti.tensorPow lineBundle.obj (e * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W'' d s''))).op
            (sectionMap W'' (e * d) ⟨t''.1 ^ d, by
              rw [mul_comm]
              exact SetLike.pow_mem_graded d t''.2⟩)) =
        (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W'' d s'') ⊓
          (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W'' e t'') := by
      have h2 : (TauCeti.tensorPow lineBundle.obj (e * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W'' d s''))).op
            (sectionMap W'' (e * d) ⟨t''.1 ^ d, by
              rw [mul_comm]
              exact SetLike.pow_mem_graded d t''.2⟩) =
          (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (mul_comm d e))).hom.app
            ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W'' d s''))
            ((TauCeti.tensorPow lineBundle.obj (d * e)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W'' d s''))).op
              (sectionMap W'' (d * e) ⟨t''.1 ^ d, SetLike.pow_mem_graded d t''.2⟩)) := by
        have hsec : (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
              (mul_comm d e))).hom.app (p.left ⁻¹ᵁ W''.1)
            (sectionMap W'' (d * e) ⟨t''.1 ^ d, SetLike.pow_mem_graded d t''.2⟩) =
          sectionMap W'' (e * d) ⟨t''.1 ^ d, by
            rw [mul_comm]
            exact SetLike.pow_mem_graded d t''.2⟩ :=
          sectionMap_congr x y p lineBundle A sectionMap W'' (mul_comm d e) _ _ rfl
        rw [← hsec, hnat]
      rw [h2, Scheme.Modules.nonvanishingLocus_hom_app]
      exact hloc_pow e t'' d hd
    have hz_t'' : z ∈ (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
        (sectionMap W'' e t'') := by
      have hchart := hφring'' e ⟨t''.1 ^ d, by
        rw [mul_comm]
        exact SetLike.pow_mem_graded d t''.2⟩
      have hproof : z ∈ (TauCeti.tensorPow lineBundle.obj (e * d)).nonvanishingLocus
          (φring'' (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W''.1)
              s''.2 e (t''.1 ^ d) (by
                rw [smul_eq_mul, mul_comm]
                exact SetLike.pow_mem_graded d t''.2)) •
            (TauCeti.tensorPow lineBundle.obj (e * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W'' d s''))).op
              (sectionMap W'' (e * d) ⟨s''.1 ^ e, SetLike.pow_mem_graded e s''.2⟩)) := by
        rw [Scheme.Modules.nonvanishingLocus_smul]
        exact ⟨hzbas, by
          rw [hloc_pow d s'' e he]
          exact ⟨hz_s'', hz_s''⟩⟩
      have hmem := (congrArg (fun u => z ∈ (TauCeti.tensorPow lineBundle.obj (e * d)).nonvanishingLocus u) hchart).mpr hproof
      rw [hloc_t] at hmem
      exact hmem.2
    exact hle_t'' hz_t''
  · -- `⊇`: agreement on the overlap and factoring through the `k`-chart.
    intro hzUk
    obtain ⟨φring, φ, -, -, hFeq⟩ :=
      (hF ⟨W', e, he, t⟩).spec p.left lineBundle A sectionMap W' e he t _
    have hmorph : X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ≫
        F ⟨W, d, hd, s⟩ =
      (X.homOfLE (inf_le_right :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t)) ≫
        φ) ≫ (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
          A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) := by
      calc X.homOfLE (inf_le_left :
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
                (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ≫
            F ⟨W, d, hd, s⟩
          = X.homOfLE (inf_le_right :
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
                (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
              (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t)) ≫
            F ⟨W', e, he, t⟩ := hagree
        _ = X.homOfLE (inf_le_right :
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
                (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
              (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t)) ≫
            (φ ≫ Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
              A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) :=
          congrArg (X.homOfLE (inf_le_right :
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
                (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
              (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t)) ≫ ·)
            hFeq
        _ = (X.homOfLE (inf_le_right :
              (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
                (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
              (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t)) ≫
            φ) ≫ (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
              A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) :=
          (Category.assoc _ _ _).symm
    have h1 : (X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))).opensRange =
        ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).ι ⁻¹ᵁ
          (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) := by
      ext ⟨z, hz⟩
      constructor
      · intro hmem
        obtain ⟨pt, hpt⟩ := Scheme.Hom.mem_opensRange.mp hmem
        have hv := congrArg Subtype.val hpt
        have hv2 : pt.val = z := (Scheme.homOfLE_apply _ _).symm.trans hv
        exact (hv2 ▸ pt.2).2
      · intro hzUk
        have hzUk2 : z ∈ (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
            (sectionMap W' e t) := hzUk
        exact ⟨⟨z, ⟨hz, hzUk2⟩⟩, Scheme.homOfLE_apply' inf_le_left z ⟨hz, hzUk2⟩⟩
    have h2 : (X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ≫
        F ⟨W, d, hd, s⟩) ⁻¹ᵁ
        (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
          A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩).opensRange = ⊤ := by
      rw [hmorph, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange]
      simp
    have h3 : X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ⁻¹ᵁ
        (F ⟨W, d, hd, s⟩ ⁻¹ᵁ
          (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
            A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩).opensRange) = ⊤ := by
      rw [← Scheme.Hom.comp_preimage]
      exact h2
    have hmem : (⟨z, hz⟩ :
        ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme) ∈
        (X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))).opensRange := by
      rw [h1]
      exact hzUk
    obtain ⟨pt, hpt⟩ := Scheme.Hom.mem_opensRange.mp hmem
    have hpt2 : pt ∈ X.homOfLE (inf_le_left :
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ⊓
            (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ⁻¹ᵁ
        (F ⟨W, d, hd, s⟩ ⁻¹ᵁ
          (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
            A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩).opensRange) := by
      rw [h3]
      exact TopologicalSpace.Opens.mem_top _
    have hfinal : F ⟨W, d, hd, s⟩ ⟨z, hz⟩ ∈
        (Proj.awayι (A.obj.gradedSectionsGrading W'.1) t.1 t.2 he ≫
          A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩).opensRange := by
      rw [← hpt]
      exact hpt2
    exact hfinal

end HodgeAtoms
