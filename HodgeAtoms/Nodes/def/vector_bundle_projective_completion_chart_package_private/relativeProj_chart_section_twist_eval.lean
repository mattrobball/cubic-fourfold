module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiQuasicoherentSheaf
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.pullbackCompIsoId_section_apply

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Over an affine open `U` of `T`, a section `s : T ⟶ Proj_T(A)` pulling back a degree-one
quotient map `uQ : π^* F ⟶ 𝒪(1)` (compatible with `φ : F ⟶ A₁`) to `q₀ : F ⟶ L` with
trivialization `e : L ≅ 𝒪_T` lifts to the chart `Proj (Γ(A, U))` with a trivialization
`γ : sU^* 𝒪(1) ≅ 𝒪_U` carrying each degree-one section `φ(m) / 1` to the pullback of
`e(q₀(m))`. -/
@[blueprint "HodgeAtoms.Stack.relativeProj_chart_section_twist_eval"]
theorem relativeProj_chart_section_twist_eval
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent]
    (F L : T.Modules) (e : L ≅ 𝟙_ T.Modules) (q₀ : F ⟶ L)
    (uQ : (Scheme.Modules.pullback A.relativeProjToBase).obj F ⟶ A.relativeProjTwistingSheaf 1)
    (s : T ⟶ A.relativeProj) (hs : s ≫ A.relativeProjToBase = 𝟙 T)
    (α : (Scheme.Modules.pullback s).obj (A.relativeProjTwistingSheaf 1) ≅ L)
    (hα : (Scheme.Modules.pullbackCompIsoId hs).inv.app F ≫
        (Scheme.Modules.pullback s).map uQ ≫ α.hom = q₀)
    (U : T.AffineZariskiSite)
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
        Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom ⊤
          (U.toOpens.ι.pullbackSectionsLE (𝟙_ T.Modules) U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
            (Scheme.Modules.Hom.app e.hom U.toOpens (Scheme.Modules.Hom.app q₀ U.toOpens m))) := by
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
    (Scheme.Modules.pullback U.toOpens.ι).mapIso (α ≪≫ e) ≪≫
    Scheme.Modules.pullbackObjUnitIso U.toOpens.ι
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
  have hstep5 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback U.toOpens.ι).map (α ≪≫ e).hom) ⊤
        (U.toOpens.ι.pullbackSectionsLE
          ((Scheme.Modules.pullback s).obj (A.relativeProjTwistingSheaf 1))
          U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
          (s.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le qm)) =
      U.toOpens.ι.pullbackSectionsLE (𝟙_ T.Modules) U.toOpens ⊤ U.toOpens.ι_preimage_self.ge
        (Scheme.Modules.Hom.app e.hom U.toOpens (Scheme.Modules.Hom.app q₀ U.toOpens m)) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    have hinner : Scheme.Modules.Hom.app (α ≪≫ e).hom U.toOpens
          (s.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) U.toOpens hs_le qm) =
        Scheme.Modules.Hom.app e.hom U.toOpens (Scheme.Modules.Hom.app q₀ U.toOpens m) := by
      simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app]
      apply congrArg (Scheme.Modules.Hom.app e.hom U.toOpens)
      rw [← hpull_uQ, hsec_comp, Scheme.Hom.pullbackSectionsLE_naturality]
      rfl
    exact congrArg (U.toOpens.ι.pullbackSectionsLE (𝟙_ T.Modules) U.toOpens ⊤
      U.toOpens.ι_preimage_self.ge) hinner
  have hγ_app : Scheme.Modules.Hom.app γ.hom ⊤
        (sU.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ τm) =
      Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso U.toOpens.ι).hom ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback U.toOpens.ι).map (α ≪≫ e).hom) ⊤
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

end HodgeAtoms.Stack
