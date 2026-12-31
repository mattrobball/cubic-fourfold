module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property.api
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso.api
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_spec.glued_pullback_unit
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The degree-zero chart identifications transport the affine unit to the relative degree-zero
twisting sheaf. -/
theorem relativeProjTwistingSheafUnitSpec
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S) :
    ∃ one, relativeProjTwistingSheafUnitAgreesOnCharts A one := by
  let F := A.obj.relativeProjGluingData.functor
  let D := A.obj.relativeProjTwistingSheafGlueData 0
  let v : ∀ j : S.AffineZariskiSite, 𝟙_ (F.obj j).Modules ⟶ D.obj j :=
    fun j => (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading j.toOpens)).hom
  have hv : ∀ {i j : S.AffineZariskiSite} (k : i ⟶ j),
      (SheafOfModules.unitToPushforwardObjUnit (colimit.ι F j).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (colimit.ι F j)).map (v j)) ≫ D.transition k =
      SheafOfModules.unitToPushforwardObjUnit (colimit.ι F i).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (colimit.ι F i)).map (v i) := by
    let u (i : S.AffineZariskiSite) : 𝟙_ (colimit F).Modules ⟶
        (Scheme.Modules.pushforward (colimit.ι F i)).obj (D.obj i) :=
      SheafOfModules.unitToPushforwardObjUnit (colimit.ι F i).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (colimit.ι F i)).map (v i)
    have huv : ∀ {i j : S.AffineZariskiSite} (k : i ⟶ j),
        u j ≫ D.transition k = u i := by
      have uApp (i : S.AffineZariskiSite) :
          AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _ (u i) =
            Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading i.toOpens)
              (colimit.ι F i ⁻¹ᵁ ⊤) 1 := by
        refine (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply _ (u i)).trans ?_
        change Scheme.Modules.Hom.app
            (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading i.toOpens)).hom
              (colimit.ι F i ⁻¹ᵁ ⊤) ((colimit.ι F i).app ⊤ 1) = _
        have hone : (colimit.ι F i).app ⊤ 1 =
            (1 : Γ(F.obj i, colimit.ι F i ⁻¹ᵁ ⊤)) :=
          map_one ((colimit.ι F i).app ⊤).hom
        exact (congrArg (fun a : Γ(F.obj i, colimit.ι F i ⁻¹ᵁ ⊤) =>
          Scheme.Modules.Hom.app
            (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading i.toOpens)).hom
            (colimit.ι F i ⁻¹ᵁ ⊤) a) hone).trans
              (Proj.unitIsoTwistingSheafZero_hom_app_apply _ 1)
      intro i j k
      apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).injective
      refine (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp _ (u j)
        (D.transition k)).trans ?_
      refine (congrArg ((D.transition k).app ⊤) (uApp j)).trans (Eq.trans ?_ (uApp i).symm)
      refine (A.obj.relativeProjTwistingSheafGlueData_transition_app k ⊤ 0
        (Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading j.toOpens)
          (colimit.ι F j ⁻¹ᵁ ⊤) 1)).trans ?_
      let φ := A.obj.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor S).map k)
      let hφ := A.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor k
      let hW := A.obj.colimit_ι_preimage_subset_comap_preimage k (⊤ : (colimit F).Opens)
      apply Proj.twistingSheaf.ext
      intro y
      refine (Proj.twistingSheaf.comap_apply φ hφ hW _ y).trans ?_
      have unitVal (l : S.AffineZariskiSite)
          (W : (Proj (A.obj.gradedSectionsGrading l.toOpens)).Opens) (x : W) :
          (Proj.sectionsLinearEquivTwistingSheafZero (A.obj.gradedSectionsGrading l.toOpens)
            W 1).val x = 1 :=
        (Proj.sectionsLinearEquivTwistingSheafZero_apply_apply W 1 x).trans
          HomogeneousLocalization.val_one
      refine (congrArg (ProjectiveSpectrum.TwistingSheaf.localizationsMap φ hφ y.val)
        (unitVal j _ ⟨ProjectiveSpectrum.comap φ hφ y.val, hW y.property⟩)).trans ?_
      exact (map_one _).trans (unitVal i _ y).symm
    intro i j k
    exact huv k
  obtain ⟨g, hg⟩ := gluedPullbackLift_unit_eq D v hv
  refine ⟨g, (relativeProjTwistingSheafUnitAgreesOnCharts_iff A g).2 ?_⟩
  intro i f
  let U : S.AffineZariskiSite := ⟨i.1, i.2⟩
  let G := A.obj.gradedSectionsGrading i.1
  -- Change the presentation of the chart while the equation is an abstract predicate.
  have move (P : ∀ (X Y : Scheme.{u}) (k : X ⟶ Y) (M : Y.Modules) (N : X.Modules),
      (𝟙_ Y.Modules ⟶ M) → (𝟙_ X.Modules ⟶ N) →
      (M ⟶ (Scheme.Modules.pushforward k).obj N) → Prop) :
      P (F.obj U) (colimit F) (colimit.ι F U) D.glued (D.obj U) g (v U) (D.π U) →
      P (Proj G) A.obj.relativeProj f (A.obj.relativeProjTwistingSheaf 0)
        (Proj.twistingSheaf G 0) g (Proj.unitIsoTwistingSheafZero G).hom (D.π U) :=
    fun h => h
  have hi := move (fun X Y k M N b w p =>
    (Scheme.Modules.pullback k).map b ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv M N).symm p =
    (Scheme.Modules.pullbackObjUnitIso k).hom ≫ w) (hg U)
  rw [relativeProjTwistChartIso_hom A 0 i]
  exact hi

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
