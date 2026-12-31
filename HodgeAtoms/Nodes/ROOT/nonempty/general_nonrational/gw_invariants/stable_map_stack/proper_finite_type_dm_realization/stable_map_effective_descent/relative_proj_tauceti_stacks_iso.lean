module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Spectrum
import StacksFrontier.AlgebraicGeometry.RelativeProj.DataIso
import StacksFrontier.AlgebraicGeometry.RelativeProjGlue.Basic
import StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison
import StacksFrontier.AlgebraicGeometry.RelativeProjGeneral.Basic

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.RelativeProjBridge

universe u

namespace HodgeAtoms.HilbertGraph

variable {S : Scheme.{u}} (A : CommMon (GradedObject ℕ S.Modules))
  [∀ n, (A.X n).IsQuasicoherent] (B : SheafGradedAlgebra S)

/-- **Comparison of the two relative `Proj` constructions.** If a graded ring isomorphism
between TauCeti's graded ring of sections of `A` over each affine open and the graded ring of
sections of a Stacks graded algebra `B` is compatible with restriction and with the degree-zero
structure maps, then the two relative `Proj`s are isomorphic over `S`. -/
noncomputable def over_mk_relativeProjToBase_iso
    (fwd : ∀ U : S.AffineZariskiSite,
      A.gradedSectionsGrading U.toOpens →+*ᵍ B.grading U.toOpens)
    (bwd : ∀ U : S.AffineZariskiSite,
      B.grading U.toOpens →+*ᵍ A.gradedSectionsGrading U.toOpens)
    (bwd_comp_fwd : ∀ U : S.AffineZariskiSite,
      (bwd U).comp (fwd U) = GradedRingHom.id (A.gradedSectionsGrading U.toOpens))
    (fwd_comp_bwd : ∀ U : S.AffineZariskiSite,
      (fwd U).comp (bwd U) = GradedRingHom.id (B.grading U.toOpens))
    (hres : ∀ {U V : S.Opens} (h : U ≤ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V),
      (fwd ⟨U, hU⟩).comp (A.restrictGradedSectionsGradedHom (homOfLE h))
        = (B.res h).comp (fwd ⟨V, hV⟩))
    (hbase : ∀ (U : S.AffineZariskiSite) (r : Γ(S, U.toOpens)),
      (fwd U).gradedZeroRingHom
          (algebraMap Γ(S, U.toOpens) (↥(A.gradedSectionsGrading U.toOpens 0)) r)
        = B.toGradedAlgebra.strZero U r) :
    Over.mk A.relativeProjToBase
      ≅ Over.mk (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase := by
  have hirr : ∀ U : S.AffineZariskiSite,
      HomogeneousIdeal.irrelevant (B.grading U.toOpens)
        ≤ (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens)).map (fwd U) :=
    fun U => Stacks.RelativeProj.irrelevant_le_map_of_comp_eq_id (fwd U) (bwd U)
      (fwd_comp_bwd U)
  have hcomm : ∀ (U : S.AffineZariskiSite),
      Proj.map (fwd U) (hirr U) ≫
          (Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) ≫ U.property.isoSpec.inv)
        = Stacks.AlgebraicGeometry.RelativeProj.projInclusionToOpen B U.toOpens U.property := by
    intro U
    have h0 : CommRingCat.ofHom
          (algebraMap Γ(S, U.toOpens) (↥(A.gradedSectionsGrading U.toOpens 0)))
        ≫ CommRingCat.ofHom (fwd U).gradedZeroRingHom = B.toGradedAlgebra.strZero U :=
      ConcreteCategory.ext_apply fun r => hbase U r
    have step1 : Proj.map (fwd U) (hirr U)
          ≫ Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens)
        = Proj.toSpecZero (B.grading U.toOpens)
          ≫ Spec.map (B.toGradedAlgebra.strZero U) := by
      rw [Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, ← Spec.map_comp, h0]
    rw [← Category.assoc, step1, Category.assoc]
    rfl
  have hirr' : ∀ U : S.AffineZariskiSite,
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens)
        ≤ (HomogeneousIdeal.irrelevant (B.grading U.toOpens)).map (bwd U) :=
    fun U => Stacks.RelativeProj.irrelevant_le_map_of_comp_eq_id (bwd U) (fwd U)
      (bwd_comp_fwd U)
  let e : ∀ U : S.AffineZariskiSite,
      Proj (B.grading U.toOpens) ≅ Proj (A.gradedSectionsGrading U.toOpens) := fun U =>
    { hom := Proj.map (fwd U) (hirr U)
      inv := Proj.map (bwd U) (hirr' U)
      hom_inv_id := by
        rw [← Proj.map_comp]
        exact (Proj.map_congr (fwd_comp_bwd U) _ _).trans Proj.map_id
      inv_hom_id := by
        rw [← Proj.map_comp]
        exact (Proj.map_congr (bwd_comp_fwd U) _ _).trans Proj.map_id }
  have hmapB : ∀ {U V : S.AffineZariskiSite} (φ : U ⟶ V),
      (Stacks.AlgebraicGeometry.RelativeProjGlue.chartFunctor B.toGradedAlgebra).map φ
        = Proj.map (B.toGradedAlgebra.res (Scheme.AffineZariskiSite.toOpens_mono φ.le))
          (Stacks.AlgebraicGeometry.RelativeProjGlue.irrelevant_le_map_res_of_le
            B.toGradedAlgebra φ.le _) := by
    intro U V φ
    exact Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map _ _ _ _
      (Stacks.AlgebraicGeometry.RelativeProjGlue.mapDomain_res_eq_top_of_le
        B.toGradedAlgebra φ.le _)
  have hmapA : ∀ {U V : S.AffineZariskiSite} (φ : U ⟶ V),
      A.relativeProjFunctor.map φ
        = Proj.map (A.restrictGradedSectionsGradedHom
            (homOfLE (Scheme.AffineZariskiSite.toOpens_mono φ.le)))
          (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor φ) := by
    intro U V φ
    have hφ : (Scheme.AffineZariskiSite.toOpensFunctor S).map φ
        = homOfLE (Scheme.AffineZariskiSite.toOpens_mono φ.le) := Subsingleton.elim _ _
    have h1 := A.relativeProjGluingData_functor_map φ
    rw [hφ] at h1
    exact h1
  let natIso : Stacks.AlgebraicGeometry.RelativeProjGlue.chartFunctor B.toGradedAlgebra ≅ A.relativeProjFunctor :=
    NatIso.ofComponents e fun {U V} φ => by
      rw [hmapB φ, hmapA φ]
      show Proj.map (B.toGradedAlgebra.res (Scheme.AffineZariskiSite.toOpens_mono φ.le)) _
          ≫ Proj.map (fwd V) (hirr V)
        = Proj.map (fwd U) (hirr U)
          ≫ Proj.map (A.restrictGradedSectionsGradedHom
            (homOfLE (Scheme.AffineZariskiSite.toOpens_mono φ.le))) _
      set h := Scheme.AffineZariskiSite.toOpens_mono φ.le with hh
      have step1 : Proj.map (B.toGradedAlgebra.res h)
            (Stacks.AlgebraicGeometry.RelativeProjGlue.irrelevant_le_map_res_of_le
              B.toGradedAlgebra φ.le h)
            ≫ Proj.map (fwd V) (hirr V)
          = Proj.map ((B.toGradedAlgebra.res h).comp (fwd V))
            (HomogeneousIdeal.irrelevant_le_map_comp (hirr V)
              (Stacks.AlgebraicGeometry.RelativeProjGlue.irrelevant_le_map_res_of_le
                B.toGradedAlgebra φ.le h)) :=
        (Proj.map_comp (𝒜 := A.gradedSectionsGrading V.toOpens)
          (ℬ := B.grading V.toOpens) (𝒞 := B.grading U.toOpens)
          (fwd V) (B.res h) (hirr V)
          (Stacks.AlgebraicGeometry.RelativeProjGlue.irrelevant_le_map_res_of_le
            B.toGradedAlgebra φ.le h)).symm
      have step2 : Proj.map ((B.toGradedAlgebra.res h).comp (fwd V))
            (HomogeneousIdeal.irrelevant_le_map_comp (hirr V)
              (Stacks.AlgebraicGeometry.RelativeProjGlue.irrelevant_le_map_res_of_le
                B.toGradedAlgebra φ.le h))
          = Proj.map ((fwd U).comp (A.restrictGradedSectionsGradedHom (homOfLE h)))
            (HomogeneousIdeal.irrelevant_le_map_comp
              (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor φ) (hirr U)) :=
        Proj.map_congr (hres h U.property V.property).symm _ _
      have step3 : Proj.map ((fwd U).comp (A.restrictGradedSectionsGradedHom (homOfLE h)))
            (HomogeneousIdeal.irrelevant_le_map_comp
              (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor φ) (hirr U))
          = Proj.map (fwd U) (hirr U)
            ≫ Proj.map (A.restrictGradedSectionsGradedHom (homOfLE h))
              (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor φ) :=
        Proj.map_comp (𝒜 := A.gradedSectionsGrading V.toOpens)
          (ℬ := A.gradedSectionsGrading U.toOpens) (𝒞 := B.grading U.toOpens)
          (A.restrictGradedSectionsGradedHom (homOfLE h)) (fwd U)
          (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor φ) (hirr U)
      exact step1.trans (step2.trans step3)
  haveI : ∀ {U V : S.AffineZariskiSite} (φ : U ⟶ V),
      IsOpenImmersion ((Stacks.AlgebraicGeometry.RelativeProjGlue.chartFunctor
        B.toGradedAlgebra).map φ) := by
    intro U V φ
    obtain ⟨f, hf⟩ := φ.le
    have hU : U = V.basicOpen f := Subtype.ext hf.symm
    subst hU
    exact inferInstanceAs (IsOpenImmersion (B.toGradedAlgebra.resMap V f))
  haveI : ((Stacks.AlgebraicGeometry.RelativeProjGlue.chartFunctor B.toGradedAlgebra)
      ⋙ Scheme.forget).IsLocallyDirected :=
    Stacks.AlgebraicGeometry.RelativeProjGlue.isLocallyDirected_chartFunctor
      (𝒜 := B.toGradedAlgebra)
  let eTot : (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
        B.toGradedAlgebra).glued ≅ A.relativeProj :=
    HasColimit.isoOfNatIso natIso
  haveI : HasColimit A.relativeProjFunctor :=
    inferInstanceAs (HasColimit A.relativeProjGluingData.functor)
  haveI : HasColimit (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
      B.toGradedAlgebra).functor :=
    inferInstanceAs (HasColimit
      (Stacks.AlgebraicGeometry.RelativeProjGlue.chartFunctor B.toGradedAlgebra))
  have hbaseTot : eTot.hom ≫ A.relativeProjToBase
      = (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase := by
    apply colimit.hom_ext
    rintro ⟨U, hU⟩
    have hι : colimit.ι (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
          B.toGradedAlgebra).functor ⟨U, hU⟩ ≫ eTot.hom
        = Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩) ≫ A.relativeProjCover.f ⟨U, hU⟩ :=
      HasColimit.ι_isoOfNatIso_hom natIso ⟨U, hU⟩
    have hR : colimit.ι (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
          B.toGradedAlgebra).functor ⟨U, hU⟩
        ≫ (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase
        = B.toGradedAlgebra.toBase ⟨U, hU⟩ :=
      Stacks.AlgebraicGeometry.RelativeProjGlue.chart_relativeProjToBase
        B.toGradedAlgebra ⟨U, hU⟩
    have s1 : colimit.ι (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
            B.toGradedAlgebra).functor ⟨U, hU⟩ ≫ (eTot.hom ≫ A.relativeProjToBase)
        = (Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩) ≫ A.relativeProjCover.f ⟨U, hU⟩)
          ≫ A.relativeProjToBase :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.relativeProjToBase) hι)
    have s2 : (Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩) ≫ A.relativeProjCover.f ⟨U, hU⟩)
          ≫ A.relativeProjToBase
        = Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩)
          ≫ (Proj.toSpecCoeff (A.gradedSectionsGrading U) ≫ hU.fromSpec) :=
      (Category.assoc _ _ _).trans
        (congrArg _ (A.relativeProjCover_f_relativeProjToBase ⟨U, hU⟩))
    have s3 : Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩)
          ≫ (Proj.toSpecCoeff (A.gradedSectionsGrading U) ≫ hU.fromSpec)
        = colimit.ι (Stacks.AlgebraicGeometry.RelativeProjGlue.relativeGluingData
            B.toGradedAlgebra).functor ⟨U, hU⟩
          ≫ (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase := by
      rw [← hU.isoSpec_inv_ι,
        ← Category.assoc (Proj.toSpecCoeff (A.gradedSectionsGrading U))
          hU.isoSpec.inv U.ι,
        ← Category.assoc (Proj.map (fwd ⟨U, hU⟩) (hirr ⟨U, hU⟩))
          (Proj.toSpecCoeff (A.gradedSectionsGrading U) ≫ hU.isoSpec.inv) U.ι,
        hcomm ⟨U, hU⟩, hR]
      have hPI : Stacks.AlgebraicGeometry.RelativeProj.projInclusionToOpen B U
            (⟨U, hU⟩ : S.AffineZariskiSite).property
          = B.toGradedAlgebra.toOpen ⟨U, hU⟩ := rfl
      rw [hPI]
      exact Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.toOpen_ι
        B.toGradedAlgebra ⟨U, hU⟩
    exact s1.trans (s2.trans s3)
  have h1 : eTot.inv ≫ (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase
      = A.relativeProjToBase := by
    have h := congrArg (fun f => eTot.inv ≫ f) hbaseTot
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  exact Over.isoMk eTot.symm h1

end HodgeAtoms.HilbertGraph
