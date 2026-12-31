module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import StacksFrontier.RingTheory.GradedAlgebra.HomogeneousAnnihilator
import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiQuasicoherentSheaf
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.proj_basicOpen_and_chartHomEquiv_of_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.pullbackCompIsoId_section_apply

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- On an affine open `U` trivializing `L`, a section `s` of a relative `Proj` whose twisting sheaf
pulls back to `L` lifts to the chart over `U`, and degree-one sections evaluate to the images under
`q₀`. -/
private theorem relativeProj_chart_section_twist_eval_local
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent]
    (F L : T.Modules) (q₀ : F ⟶ L)
    (uQ : (Scheme.Modules.pullback A.relativeProjToBase).obj F ⟶ A.relativeProjTwistingSheaf 1)
    (s : T ⟶ A.relativeProj) (hs : s ≫ A.relativeProjToBase = 𝟙 T)
    (α : (Scheme.Modules.pullback s).obj (A.relativeProjTwistingSheaf 1) ≅ L)
    (hα : (Scheme.Modules.pullbackCompIsoId hs).inv.app F ≫
        (Scheme.Modules.pullback s).map uQ ≫ α.hom = q₀)
    (U : T.AffineZariskiSite)
    (eU : (Scheme.Modules.pullback U.toOpens.ι).obj L ≅ 𝟙_ U.toOpens.toScheme.Modules)
    (φ : F ⟶ A.X 1)
    (huQ : ∀ (m : Γ(F, U.toOpens)),
      Scheme.Modules.Hom.app uQ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        (A.relativeProjToBase.pullbackSections F U.toOpens m) =
      (A.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens
        (Scheme.Modules.Hom.app φ U.toOpens m)) :
    let 𝒜 := A.gradedSectionsGrading U.toOpens
    ∃ (sU : U.toOpens.toScheme ⟶ Proj 𝒜)
      (hsU_fac : sU ≫ A.relativeProjCover.f U = U.toOpens.ι ≫ s)
      (γ : (Scheme.Modules.pullback sU).obj (Proj.twistingSheaf 𝒜 1) ≅
        𝟙_ U.toOpens.toScheme.Modules),
      ∀ (m : Γ(F, U.toOpens)),
        Scheme.Modules.Hom.app γ.hom ⊤
          (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤
            (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤
              ⟨DirectSum.of (fun n => Γ(A.X n, U.toOpens)) 1
                (Scheme.Modules.Hom.app φ U.toOpens m),
                A.of_mem_gradedSectionsGrading 1 _⟩)) =
        Scheme.Modules.Hom.app eU.hom ⊤
          (U.toOpens.ι.pullbackSectionsLE L U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
            (Scheme.Modules.Hom.app q₀ U.toOpens m)) := by
  intro 𝒜
  let chart : Proj 𝒜 ⟶ A.relativeProj := A.relativeProjCover.f U
  have : IsOpenImmersion chart := A.isOpenImmersion_relativeProjCover_f U
  have hchart : chart = colimit.ι A.relativeProjGluingData.functor U := by
    dsimp [chart, CategoryTheory.CommMon.relativeProjCover]
    exact A.relativeProjGluingData.cover_f U
  have hchart_pre : (⊤ : (Proj 𝒜).Opens) ≤ chart ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    rw [A.relativeProjToBase_preimage U]
    intro x _
    exact ⟨x, rfl⟩
  obtain ⟨β, hβ_unit⟩ := relativeProj_chart_twistIso A U
  let π := (A.relativeProjTwistingSheafGlueData 1).π U
  have hrange : Set.range (U.toOpens.ι ≫ s).base ⊆ Set.range chart.base := by
    rintro _ ⟨x, rfl⟩
    have hx : (U.toOpens.ι ≫ s).base x ∈ A.relativeProjToBase ⁻¹ᵁ U.toOpens := by
      show A.relativeProjToBase.base ((U.toOpens.ι ≫ s).base x) ∈ U.toOpens
      have hcomp : A.relativeProjToBase.base ((U.toOpens.ι ≫ s).base x) = U.toOpens.ι.base x :=
        congrArg (fun k : U.toOpens.toScheme ⟶ T => k.base x)
          (show (U.toOpens.ι ≫ s) ≫ A.relativeProjToBase = U.toOpens.ι by
            rw [Category.assoc, hs, Category.comp_id])
      rw [hcomp]
      exact x.property
    rw [A.relativeProjToBase_preimage U] at hx
    exact hx
  let sU : U.toOpens.toScheme ⟶ Proj 𝒜 := IsOpenImmersion.lift chart (U.toOpens.ι ≫ s) hrange
  have hsU_fac : sU ≫ chart = U.toOpens.ι ≫ s :=
    IsOpenImmersion.lift_fac chart (U.toOpens.ι ≫ s) hrange
  let γ : (Scheme.Modules.pullback sU).obj (Proj.twistingSheaf 𝒜 1) ≅
      𝟙_ U.toOpens.toScheme.Modules :=
    (Scheme.Modules.pullback sU).mapIso β.symm ≪≫
    (Scheme.Modules.pullbackComp sU chart).app (A.relativeProjTwistingSheaf 1) ≪≫
    (Scheme.Modules.pullbackCongr hsU_fac).app (A.relativeProjTwistingSheaf 1) ≪≫
    (Scheme.Modules.pullbackComp U.toOpens.ι s).symm.app (A.relativeProjTwistingSheaf 1) ≪≫
    (Scheme.Modules.pullback U.toOpens.ι).mapIso α ≪≫ eU
  refine ⟨sU, hsU_fac, γ, fun m => ?_⟩
  let bm : ⨁ n, Γ(A.X n, U.toOpens) :=
    DirectSum.of (fun n => Γ(A.X n, U.toOpens)) 1 (Scheme.Modules.Hom.app φ U.toOpens m)
  have hbm : bm ∈ 𝒜 1 :=
    A.of_mem_gradedSectionsGrading 1 (Scheme.Modules.Hom.app φ U.toOpens m)
  let τm : Γ(Proj.twistingSheaf 𝒜 1, ⊤) := Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨bm, hbm⟩
  let qm : Γ(A.relativeProjTwistingSheaf 1, A.relativeProjToBase ⁻¹ᵁ U.toOpens) :=
    Scheme.Modules.Hom.app uQ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
      (A.relativeProjToBase.pullbackSections F U.toOpens m)
  have hβ_qm : Scheme.Modules.Hom.app β.hom ⊤
        (chart.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hchart_pre qm) = τm := by
    have h1 : Scheme.Modules.Hom.app β.hom (chart ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens))
          (chart.pullbackSections (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) qm) =
        Scheme.Modules.Hom.app ((A.relativeProjTwistingSheafGlueData 1).π U)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) qm := by
      have h := congrArg (fun k =>
        Scheme.Modules.Hom.app k (A.relativeProjToBase ⁻¹ᵁ U.toOpens) qm) hβ_unit
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h
      rw [Scheme.Hom.pullbackSections_apply]
      exact h
    have h2 : Scheme.Modules.Hom.app ((A.relativeProjTwistingSheafGlueData 1).π U)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) qm =
        Proj.toTwistingSheaf 𝒜 Nat.cast_one
          (chart ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)) ⟨bm, hbm⟩ := by
      rw [show qm = (A.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens
          (Scheme.Modules.Hom.app φ U.toOpens m) from huQ m]
      exact CommMon.π_app_relativeProjToTwistingSheaf_app A Nat.cast_one U _
    have h3 := Scheme.Modules.Hom.naturality_apply β.hom (homOfLE hchart_pre)
      (chart.pullbackSections (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) qm)
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    exact h3.trans ((congrArg ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE hchart_pre).op)
        (h1.trans h2)).trans
      (Proj.res_toTwistingSheaf Nat.cast_one (homOfLE hchart_pre) ⟨bm, hbm⟩))
  have hβ_inv_τ : Scheme.Modules.Hom.app β.inv ⊤ τm =
      chart.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hchart_pre qm := by
    rw [← hβ_qm]
    have h := congrArg (fun k => Scheme.Modules.Hom.app k ⊤
      (chart.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hchart_pre qm)) β.hom_inv_id
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      Scheme.Modules.Hom.id_app, ModuleCat.id_apply] at h
    exact h
  have hpull_uQ : Scheme.Modules.Hom.app α.hom U.toOpens
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback s).map uQ) U.toOpens
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCompIsoId hs).inv.app F)
            U.toOpens m)) =
      Scheme.Modules.Hom.app q₀ U.toOpens m := by
    have h := congrArg (fun k => Scheme.Modules.Hom.app k U.toOpens m) hα
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply] at h
    exact h
  have hs_le : U.toOpens ≤ s ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    rw [← Scheme.Hom.comp_preimage, hs]
    exact le_rfl
  have hsec_comp : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCompIsoId hs).inv.app F)
        U.toOpens m =
      s.pullbackSectionsLE ((Scheme.Modules.pullback A.relativeProjToBase).obj F)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le
        (A.relativeProjToBase.pullbackSections F U.toOpens m) :=
    pullbackCompIsoId_section_apply A.relativeProjToBase s hs F U.toOpens hs_le m
  have hU_le : (⊤ : U.toOpens.toScheme.Opens) ≤
      (U.toOpens.ι ≫ s) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    rw [← Scheme.Hom.comp_preimage, Category.assoc, hs, Category.comp_id]
    exact U.toOpens.ι_preimage_self.ge
  have hsU_le : (⊤ : U.toOpens.toScheme.Opens) ≤
      (sU ≫ chart) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    rw [hsU_fac]; exact hU_le
  have hstep1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback sU).map β.inv) ⊤
        (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ τm) =
      sU.pullbackSectionsLE ((Scheme.Modules.pullback chart).obj (A.relativeProjTwistingSheaf 1))
        ⊤ ⊤ sU.preimage_top.ge
        (chart.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hchart_pre qm) := by
    rw [← Scheme.Hom.pullbackSectionsLE_top]
    exact (Scheme.Hom.pullbackSectionsLE_naturality (g := sU)
      (M := Proj.twistingSheaf 𝒜 1) (U := ⊤) (V := ⊤) (hV := sU.preimage_top.ge)
      (φ := β.inv) (s := τm)).trans
      (congrArg (sU.pullbackSectionsLE
        ((Scheme.Modules.pullback chart).obj (A.relativeProjTwistingSheaf 1))
        ⊤ ⊤ sU.preimage_top.ge) hβ_inv_τ)
  have hstep2 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp sU chart).hom.app
          (A.relativeProjTwistingSheaf 1)) ⊤
        (sU.pullbackSectionsLE ((Scheme.Modules.pullback chart).obj (A.relativeProjTwistingSheaf 1))
          ⊤ ⊤ sU.preimage_top.ge
          (chart.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hchart_pre qm)) =
      (sU ≫ chart).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hsU_le qm := by
    rw [← Scheme.Hom.pullbackSectionsLE_comp chart (A.relativeProjTwistingSheaf 1)
      (A.relativeProjToBase ⁻¹ᵁ U.toOpens) sU ⊤ hchart_pre (W := ⊤) sU.preimage_top.ge qm]
    have h := congrArg (fun k => Scheme.Modules.Hom.app k ⊤
      ((sU ≫ chart).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hsU_le qm))
      ((Scheme.Modules.pullbackComp sU chart).inv_hom_id_app (A.relativeProjTwistingSheaf 1))
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      Scheme.Modules.Hom.id_app, ModuleCat.id_apply] at h
    exact h
  have hstep3 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hsU_fac).hom.app
          (A.relativeProjTwistingSheaf 1)) ⊤
        ((sU ≫ chart).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hsU_le qm) =
      (U.toOpens.ι ≫ s).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hU_le qm :=
    Scheme.Hom.pullbackSectionsLE_congr (sU ≫ chart) (A.relativeProjTwistingSheaf 1)
      (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hsU_le hsU_fac qm
  have hstep4 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp U.toOpens.ι s).inv.app
          (A.relativeProjTwistingSheaf 1)) ⊤
        ((U.toOpens.ι ≫ s).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hU_le qm) =
      U.toOpens.ι.pullbackSectionsLE
        ((Scheme.Modules.pullback s).obj (A.relativeProjTwistingSheaf 1))
        U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
        (s.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le qm) :=
    Scheme.Hom.pullbackSectionsLE_comp s (A.relativeProjTwistingSheaf 1)
      (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens.ι U.toOpens hs_le (W := ⊤)
      U.toOpens.ι_preimage_self.ge qm
  have hstep5 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback U.toOpens.ι).map α.hom) ⊤
        (U.toOpens.ι.pullbackSectionsLE
          ((Scheme.Modules.pullback s).obj (A.relativeProjTwistingSheaf 1))
          U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
          (s.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le qm)) =
      U.toOpens.ι.pullbackSectionsLE L U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
        (Scheme.Modules.Hom.app q₀ U.toOpens m) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    have hinner : Scheme.Modules.Hom.app α.hom U.toOpens
          (s.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le qm) =
        Scheme.Modules.Hom.app q₀ U.toOpens m := by
      rw [← hpull_uQ, hsec_comp, Scheme.Hom.pullbackSectionsLE_naturality]
    exact congrArg (U.toOpens.ι.pullbackSectionsLE L U.toOpens ⊤
      U.toOpens.ι_preimage_self.ge) hinner
  have hγ_app : Scheme.Modules.Hom.app γ.hom ⊤
        (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ τm) =
      Scheme.Modules.Hom.app eU.hom ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback U.toOpens.ι).map α.hom) ⊤
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp U.toOpens.ι s).inv.app
            (A.relativeProjTwistingSheaf 1)) ⊤
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hsU_fac).hom.app
              (A.relativeProjTwistingSheaf 1)) ⊤
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp sU chart).hom.app
                (A.relativeProjTwistingSheaf 1)) ⊤
                (Scheme.Modules.Hom.app ((Scheme.Modules.pullback sU).map β.inv) ⊤
                  (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ τm)))))) := by
    dsimp only [γ, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Scheme.Modules.Hom.comp_app]
    rfl
  rw [hγ_app, hstep1, hstep2, hstep3, hstep4, hstep5]

/-- A section of a projective bundle is determined by the invertible quotient it cuts out. -/
theorem projectiveBundle_section_eq_of_epi
    {T : Scheme.{u}} (F : QuasicoherentSheaf T) (L : InvertibleSheaf T)
    (q₀ : F.obj ⟶ L.obj) [Epi q₀]
    (s₁ s₂ : T ⟶ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle T F.obj)
    (hs₁ : s₁ ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj = 𝟙 T)
    (hs₂ : s₂ ≫ TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection T F.obj = 𝟙 T)
    (α₁ : (Scheme.Modules.pullback s₁).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj)
    (α₂ : (Scheme.Modules.pullback s₂).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T F.obj 1).obj ≅ L.obj)
    (hα₁ : (Scheme.Modules.pullbackCompIsoId hs₁).inv.app F.obj ≫
        (Scheme.Modules.pullback s₁).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj) ≫
        α₁.hom = q₀)
    (hα₂ : (Scheme.Modules.pullbackCompIsoId hs₂).inv.app F.obj ≫
        (Scheme.Modules.pullback s₂).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj) ≫
        α₂.hom = q₀) :
    s₁ = s₂ := by
  let A : CommMon (GradedObject ℕ T.Modules) := ((gradedSymmetricAlgebra T).obj F).obj
  suffices hloc : ∀ (U : T.AffineZariskiSite)
      (_ : (Scheme.Modules.pullback U.toOpens.ι).obj L.obj ≅ 𝟙_ U.toOpens.toScheme.Modules),
      U.toOpens.ι ≫ s₁ = U.toOpens.ι ≫ s₂ by
    have hcov : ∀ x : T, ∃ U : T.AffineZariskiSite, x ∈ U.toOpens ∧
        Nonempty ((Scheme.Modules.pullback U.toOpens.ι).obj L.obj ≅
          𝟙_ U.toOpens.toScheme.Modules) := by
      intro x
      obtain ⟨U, hU, hx, -, ⟨e⟩⟩ :=
        Scheme.Modules.exists_isAffineOpen_mem_trivialization_le L.obj
          (show x ∈ (⊤ : T.Opens) from trivial)
      exact ⟨⟨U, hU⟩, hx,
        ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj).symm ≪≫ e.symm⟩⟩
    choose U hxU eU using hcov
    refine (T.openCoverOfIsOpenCover (fun x => (U x).toOpens)
      (TopologicalSpace.IsOpenCover.mk (top_le_iff.mp fun x _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩))).hom_ext _ _ fun x => ?_
    exact hloc (U x) (eU x).some
  intro U eU
  let 𝒜 := A.gradedSectionsGrading U.toOpens
  have hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set (⨁ n, Γ(A.X n, U.toOpens))) = ⊤ :=
    CommMon.isGeneratedInDegreeOne_iff.mp (isGeneratedInDegreeOne_gradedSymmetricAlgebra F)
      U.toOpens U.property
  obtain ⟨l₀, hl₀⟩ := (Scheme.Modules.bijective_pullbackSectionsLE_ι L.obj U.toOpens ⊤ rfl).2
    (Scheme.Modules.Hom.app eU.inv ⊤ (1 : Γ(U.toOpens.toScheme, ⊤)))
  have hqE : @Epi T.Modules _ F.obj L.obj q₀ := ‹Epi q₀›
  obtain ⟨m₀, hm₀⟩ := @Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen _ F.obj L.obj
    q₀ hqE _ _ U.toOpens U.property l₀
  have hone : Scheme.Modules.Hom.app eU.hom ⊤
      (U.toOpens.ι.pullbackSectionsLE L.obj U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
        (Scheme.Modules.Hom.app q₀ U.toOpens m₀)) = (1 : Γ(U.toOpens.toScheme, ⊤)) := by
    have h := congrArg (fun k : 𝟙_ U.toOpens.toScheme.Modules ⟶ 𝟙_ U.toOpens.toScheme.Modules =>
      Scheme.Modules.Hom.app k ⊤ (1 : Γ(U.toOpens.toScheme, ⊤))) eU.inv_hom_id
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      Scheme.Modules.Hom.id_app, ModuleCat.id_apply] at h
    exact (congrArg (fun z => Scheme.Modules.Hom.app eU.hom ⊤
      (U.toOpens.ι.pullbackSectionsLE L.obj U.toOpens ⊤ U.toOpens.ι_preimage_self.ge z)) hm₀).trans
      ((congrArg (Scheme.Modules.Hom.app eU.hom ⊤) hl₀).trans h)
  let b (m : Γ(F.obj, U.toOpens)) : ⨁ n, Γ(A.X n, U.toOpens) :=
    DirectSum.of (fun n => Γ(A.X n, U.toOpens)) 1
      (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m)
  have hb (m : Γ(F.obj, U.toOpens)) : b m ∈ 𝒜 1 :=
    A.of_mem_gradedSectionsGrading 1
      (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m)
  let uQ : (Scheme.Modules.pullback A.relativeProjToBase).obj F.obj ⟶ A.relativeProjTwistingSheaf 1 :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T F.obj
  have huQ : ∀ m : Γ(F.obj, U.toOpens),
      Scheme.Modules.Hom.app uQ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        (A.relativeProjToBase.pullbackSections F.obj U.toOpens m) =
      (A.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens
        (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens m) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient_app_pullbackSections
      T F.obj U.toOpens
  obtain ⟨s₁U, hs₁U_fac, γ₁, hγ₁⟩ := relativeProj_chart_section_twist_eval_local A F.obj L.obj q₀ uQ
    s₁ hs₁ α₁ hα₁ U eU (gradedSymmetricAlgebraXOneIso F).inv huQ
  obtain ⟨s₂U, hs₂U_fac, γ₂, hγ₂⟩ := relativeProj_chart_section_twist_eval_local A F.obj L.obj q₀ uQ
    s₂ hs₂ α₂ hα₂ U eU (gradedSymmetricAlgebraXOneIso F).inv huQ
  obtain ⟨hs₁U_open, hchart₁⟩ := proj_basicOpen_and_chartHomEquiv_of_twistIso 𝒜 hgen (hb m₀) s₁U γ₁
    ((hγ₁ m₀).trans hone)
  obtain ⟨hs₂U_open, hchart₂⟩ := proj_basicOpen_and_chartHomEquiv_of_twistIso 𝒜 hgen (hb m₀) s₂U γ₂
    ((hγ₂ m₀).trans hone)
  have hchart_eq :
      Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 (hb m₀) Nat.one_pos
          U.toOpens.toScheme ⟨s₁U, hs₁U_open⟩ =
        Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒜 (hb m₀) Nat.one_pos
          U.toOpens.toScheme ⟨s₂U, hs₂U_open⟩ := by
    apply CommRingCat.hom_ext
    apply Stacks.HomogeneousLocalization.Away.ringHom_ext_of_adjoin_degreeOne (hb m₀) hgen
    intro z hz
    have hz' : z ∈ DirectSum.summand Γ(T, U.toOpens) (fun n => Γ(A.X n, U.toOpens)) 1 := by
      simpa [𝒜, CommMon.gradedSectionsGrading] using hz
    rw [DirectSum.summand_def] at hz'
    obtain ⟨y, hy⟩ := hz'
    let m : Γ(F.obj, U.toOpens) :=
      Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y
    have hbm : b m = z := by
      dsimp only [b, m]
      have hinv : Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens
            (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y) = y := by
        calc
          Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens
              (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens y) =
            ConcreteCategory.hom
              (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).hom U.toOpens ≫
                Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso F).inv U.toOpens) y :=
            (ModuleCat.comp_apply _ _ _).symm
          _ = Scheme.Modules.Hom.app
              ((gradedSymmetricAlgebraXOneIso F).hom ≫ (gradedSymmetricAlgebraXOneIso F).inv)
              U.toOpens y :=
            (congrArg (fun k : Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) ⟶
                Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) => ConcreteCategory.hom k y)
              (Scheme.Modules.Hom.comp_app _ _)).symm
          _ = Scheme.Modules.Hom.app
              (𝟙 (((gradedSymmetricAlgebra T).obj F).obj.X 1)) U.toOpens y :=
            congrArg (fun k => Scheme.Modules.Hom.app k U.toOpens y)
              (gradedSymmetricAlgebraXOneIso F).hom_inv_id
          _ = y :=
            (congrArg (fun k : Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) ⟶
                Γ(((gradedSymmetricAlgebra T).obj F).obj.X 1, U.toOpens) =>
              ConcreteCategory.hom k y)
              (Scheme.Modules.Hom.id_app _)).trans (ModuleCat.id_apply _ _)
      rw [hinv]
      exact hy
    subst hbm
    have e1 := hchart₁ (b m) (hb m)
    have e2 := hγ₁ m
    have e3 := hγ₂ m
    have e4 := hchart₂ (b m) (hb m)
    convert e1.trans (e2.trans (e3.symm.trans e4.symm)) using 1
  have hsU_eq : s₁U = s₂U :=
    Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.eq_of_chartHomEquiv_eq 𝒜 (hb m₀) Nat.one_pos
      hs₁U_open hs₂U_open hchart_eq
  exact hs₁U_fac.symm.trans ((congrArg (· ≫ A.relativeProjCover.f U) hsU_eq).trans hs₂U_fac)

end HodgeAtoms.Stack
