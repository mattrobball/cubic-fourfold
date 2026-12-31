module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The chart restriction isomorphism, applied to the pulled-back degree-one
section at the preimage open, gives the degree-one twisting section on the chart. -/
theorem tautologicalO1_chart_relProj_twist_preimage {T : Scheme.{u}}
    (B : CommMon (GradedObject ℕ T.Modules)) [instQC : ∀ n, (B.X n).IsQuasicoherent]
    (U : T.affineOpens) [hBι : IsOpenImmersion (B.relativeProjCover.f ⟨U.1, U.2⟩)]
    (a : Γ(B.X 1, U.1)) :
    (B.restrictRelativeProjTwistingSheafIso 1 ⟨U.1, U.2⟩).hom.app
        (B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
        (((@Scheme.Modules.restrictFunctorIsoPullback _ _
            (B.relativeProjCover.f ⟨U.1, U.2⟩) hBι).inv.app
            (B.relativeProjTwistingSheaf 1)).app
          (B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
          ((B.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (B.relativeProjTwistingSheaf 1)
            (B.relativeProjToBase ⁻¹ᵁ U.1)
            (B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
            ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a))) =
      Proj.toTwistingSheaf (B.gradedSectionsGrading U.1) (j := 1) rfl
        (B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
        ⟨DirectSum.of _ 1 a, B.of_mem_gradedSectionsGrading 1 _⟩ := by
  have h1 : (B.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (B.relativeProjTwistingSheaf 1)
        (B.relativeProjToBase ⁻¹ᵁ U.1)
        ((B.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a) =
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection (B.relativeProjCover.f ⟨U.1, U.2⟩)
        (B.relativeProjTwistingSheaf 1)
        (B.relativeProjToBase ⁻¹ᵁ U.1)
        ((B.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a) := by
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  have hrestrict : ((@Scheme.Modules.restrictFunctorIsoPullback _ _
          (B.relativeProjCover.f ⟨U.1, U.2⟩) hBι).inv.app
        (B.relativeProjTwistingSheaf 1)).app
        ((B.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
        ((B.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (B.relativeProjTwistingSheaf 1)
          (B.relativeProjToBase ⁻¹ᵁ U.1)
          ((B.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a)) =
      (B.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE ((B.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le
          (B.relativeProjToBase ⁻¹ᵁ U.1))).op
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a) := by
    rw [h1]
    exact @Stacks.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection
      _ _ (B.relativeProjCover.f ⟨U.1, U.2⟩) hBι _ _ _ le_rfl
      ((B.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le _) _
  erw [hrestrict]
  erw [CommMon.restrictRelativeProjTwistingSheafIso_hom]
  have h2 := TauCeti.ModulesGlueData.restrictGluedHom_app_apply
    (B.relativeProjTwistingSheafGlueData 1) ⟨U.1, U.2⟩
    ((B.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
    ((B.relativeProjTwistingSheaf 1).presheaf.map
      (homOfLE ((B.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le
        (B.relativeProjToBase ⁻¹ᵁ U.1))).op
      ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a))
  erw [h2, Stacks.AlgebraicGeometry.Scheme.Modules.Hom.app_presheaf_map]
  have h3 : ((B.relativeProjTwistingSheafGlueData 1).π ⟨U.1, U.2⟩).app
        (B.relativeProjToBase ⁻¹ᵁ U.1)
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a) =
      Proj.toTwistingSheaf (B.gradedSectionsGrading U.1) (j := 1) rfl
        (colimit.ι B.relativeProjGluingData.functor ⟨U.1, U.2⟩ ⁻¹ᵁ
          (B.relativeProjToBase ⁻¹ᵁ U.1))
        ⟨DirectSum.of _ 1 a,
          B.of_mem_gradedSectionsGrading 1 _⟩ :=
    CommMon.π_app_relativeProjToTwistingSheaf_app B rfl ⟨U.1, U.2⟩ _
  erw [h3]
  show (Proj.twistingSheaf (B.gradedSectionsGrading U.1) 1).presheaf.map
        (eqToHom ((B.relativeProjCover.f ⟨U.1, U.2⟩).preimage_image_eq _).symm).op
        ((Proj.twistingSheaf (B.gradedSectionsGrading U.1) 1).presheaf.map
          (homOfLE ((B.relativeProjCover.f ⟨U.1, U.2⟩).preimage_mono
            ((B.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le _))).op
          (Proj.toTwistingSheaf (B.gradedSectionsGrading U.1) (j := 1) rfl _
            ⟨DirectSum.of _ 1 _, _⟩)) = _
  erw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf]
  · exact Nat.cast_one
  · exact homOfLE le_rfl
  · exact Nat.cast_one

private theorem tautologicalO1_chart_relProj_twist_transport {T : Scheme.{u}}
    (B : CommMon (GradedObject ℕ T.Modules)) [instQC : ∀ n, (B.X n).IsQuasicoherent]
    (U : T.affineOpens) [hBι : IsOpenImmersion (B.relativeProjCover.f ⟨U.1, U.2⟩)]
    (a : Γ(B.X 1, U.1)) :
    (((Scheme.Modules.restrictFunctorIsoPullback (B.relativeProjCover.f ⟨U.1, U.2⟩)).symm.app _
        ≪≫ B.restrictRelativeProjTwistingSheafIso 1 ⟨U.1, U.2⟩).hom.app ⊤
      ((B.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (B.relativeProjTwistingSheaf 1)
        (B.relativeProjToBase ⁻¹ᵁ U.1) ⊤
        (by
          rw [show B.relativeProjToBase ⁻¹ᵁ U.1 =
                (B.relativeProjCover.f ⟨U.1, U.2⟩).opensRange from
              @CommMon.relativeProjToBase_preimage _ B instQC ⟨U.1, U.2⟩,
            Scheme.Hom.preimage_opensRange])
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a))) =
      Proj.toTwistingSheaf (B.gradedSectionsGrading U.1) (j := 1) rfl ⊤
        ⟨DirectSum.of _ 1 a, CommMon.of_mem_gradedSectionsGrading B 1 a⟩ := by
  have htop : B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1) = ⊤ := by
    rw [show B.relativeProjToBase ⁻¹ᵁ U.1 =
          (B.relativeProjCover.f ⟨U.1, U.2⟩).opensRange from
        @CommMon.relativeProjToBase_preimage _ B instQC ⟨U.1, U.2⟩,
      Scheme.Hom.preimage_opensRange]
  have key : ∀ (W : (Proj (B.gradedSectionsGrading U.1)).Opens)
      (hWle : W ≤ B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1))
      (hWeq : W = B.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.1)),
      (((Scheme.Modules.restrictFunctorIsoPullback (B.relativeProjCover.f ⟨U.1, U.2⟩)).symm.app _
          ≪≫ B.restrictRelativeProjTwistingSheafIso 1 ⟨U.1, U.2⟩).hom.app W
        ((B.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (B.relativeProjTwistingSheaf 1)
          (B.relativeProjToBase ⁻¹ᵁ U.1) W hWle
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a))) =
        Proj.toTwistingSheaf (B.gradedSectionsGrading U.1) (j := 1) rfl W
          ⟨DirectSum.of _ 1 a, CommMon.of_mem_gradedSectionsGrading B 1 a⟩ := by
    intro W hWle hWeq
    subst hWeq
    exact @tautologicalO1_chart_relProj_twist_preimage T B instQC U hBι a
  exact key ⊤ (by
    rw [show B.relativeProjToBase ⁻¹ᵁ U.1 =
          (B.relativeProjCover.f ⟨U.1, U.2⟩).opensRange from
        @CommMon.relativeProjToBase_preimage _ B instQC ⟨U.1, U.2⟩,
      Scheme.Hom.preimage_opensRange]
    exact le_top) htop.symm

/-- On a relative Proj affine-base chart, the pulled-back relative twisting sheaf is identified
with the twisting sheaf of the chart, sending each relative degree-one section to its
direct-sum degree-one section. -/
@[blueprint "tautological_o1_chart_relProj_twist"]
theorem tautologicalO1_chart_relProj_twist {T : Scheme.{u}} (D : QuasicoherentSheaf T)
    (U : T.affineOpens) :
    let A := (gradedSymmetricAlgebra T).obj D
    let Us : T.AffineZariskiSite := ⟨U.1, U.2⟩
    let ι := A.obj.relativeProjCover.f Us
    ∃ i : (Scheme.Modules.pullback ι).obj (A.obj.relativeProjTwistingSheaf 1) ≅
        Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) 1,
      ∀ a : Γ(A.obj.X 1, U.1),
        i.hom.app ⊤ (ι.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf 1)
          (A.obj.relativeProjToBase ⁻¹ᵁ Us.toOpens) ⊤
          (by
            rw [CategoryTheory.CommMon.relativeProjToBase_preimage, Scheme.Hom.preimage_opensRange])
          ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.1 a)) =
        Proj.toTwistingSheaf (A.obj.gradedSectionsGrading U.1) (j := 1) rfl ⊤
          ⟨DirectSum.of _ 1 a, CategoryTheory.CommMon.of_mem_gradedSectionsGrading A.obj 1 a⟩ := by
  set Ac := ((gradedSymmetricAlgebra T).obj D).obj with hAc
  have hQCac : ∀ n, (Ac.X n).IsQuasicoherent :=
    fun n => (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff Ac).mp
      ((gradedSymmetricAlgebra T).obj D).property n
  have hιoi : IsOpenImmersion (Ac.relativeProjCover.f ⟨U.1, U.2⟩) :=
    CommMon.isOpenImmersion_relativeProjCover_f Ac ⟨U.1, U.2⟩
  haveI := hιoi
  refine ⟨(Scheme.Modules.restrictFunctorIsoPullback (Ac.relativeProjCover.f ⟨U.1, U.2⟩)).symm.app _
      ≪≫ @CommMon.restrictRelativeProjTwistingSheafIso _ Ac hQCac 1 ⟨U.1, U.2⟩,
    fun a => @tautologicalO1_chart_relProj_twist_transport T Ac hQCac U hιoi a⟩

end HodgeAtoms
