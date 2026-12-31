module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_rees_quotient_affine_hF
import Oka.AlgebraicGeometry.Modules.CocycleTwist

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- The section of the centre ideal corresponding to `m`, pulled back along the
blowup projection and then along the affine blowup component and mapped by the
canonical quotient `q` into the pulled-back exceptional ideal, maps under the
exceptional inclusion to the pullback of `m` along the blowup projection from
the affine spectrum. This is the first of the two computations (after applying
the comparison to the structure sheaf) needed to identify the restriction of
the exceptional ideal with the degree-one Rees twist. -/
@[blueprint "exceptional_rees_quotient_affine_pullback"]
theorem exceptional_rees_quotient_affine_pullback {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens)
    (hU : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤
      (Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ) ⁻¹ᵁ U.1) :
    let u := Scheme.IdealSheafData.blowUp.ι I U
    let f := u ≫ I.blowUpπ
    let q := (pullbackComp u I.blowUpπ).inv.app I.sheaf ≫
      (pback u).map (I.pullbackSheafHom I.blowUpπ)
    ∀ m : I.ideal U,
      (((pback u).map I.exceptionalDivisor.sheafι ≫ (pullbackObjUnitIso u).hom).app ⊤
        (q.app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
          (I.sectionMk (U := U.1) (m : Γ(X, U.1))
            ((I.sections_eq_ideal U).symm ▸ m.2))))) =
        (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appTop
          ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (m : Γ(X, U.1))) := by
  intro u f q m
  have hπ : affineBlowUp.π (I.ideal U) =
      Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U)) := by
    rw [Proj.toSpecCoeff_def]
    unfold affineBlowUp.π
    congr 1
  have hqsec : q.app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
        (I.sectionMk (U := U.1) (m : Γ(X, U.1))
          ((I.sections_eq_ideal U).symm ▸ m.2))) =
      u.pullbackSectionsLE I.exceptionalDivisor.sheaf (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU
        ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) := by
    show (((pullbackComp u I.blowUpπ).inv.app I.sheaf ≫
        (pback u).map (I.pullbackSheafHom I.blowUpπ)).app ⊤
        ((u ≫ I.blowUpπ).pullbackSectionsLE I.sheaf U.1 ⊤ hU
          (I.sectionMk (U := U.1) (m : Γ(X, U.1))
            ((I.sections_eq_ideal U).symm ▸ m.2)))) = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [show ((pullbackComp u I.blowUpπ).inv.app I.sheaf).app ⊤
          ((u ≫ I.blowUpπ).pullbackSectionsLE I.sheaf U.1 ⊤ hU
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) =
        u.pullbackSectionsLE ((pback I.blowUpπ).obj I.sheaf) (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) from
      Scheme.Hom.pullbackSectionsLE_comp I.blowUpπ I.sheaf U.1 u _ le_rfl hU _]
    exact Scheme.Hom.pullbackSectionsLE_naturality ..
  have hιw : I.exceptionalDivisor.sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
        ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) =
      I.blowUpπ.appLE U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl (m : Γ(X, U.1)) := by
    unfold Scheme.IdealSheafData.exceptionalDivisor
    have hs : ∀ {Y : Scheme} (V : Y.Opens) (t : Γ(Y, V)),
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) t = t := by
      intro Y V t
      rw [Scheme.Modules.sectionsFunctor_ε]
      rfl
    have stepF : (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSections (𝟙_ X.Modules) U.1
            (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) =
        I.blowUpπ.appLE U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl (m : Γ(X, U.1)) := by
      have hε :=
        AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε
        (g := I.blowUpπ) (U := U.1)
        (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
          ((I.sections_eq_ideal U).symm ▸ m.2)))
      rw [hs U.1 (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
            ((I.sections_eq_ideal U).symm ▸ m.2))),
          hs (I.blowUpπ ⁻¹ᵁ U.1) (I.blowUpπ.app U.1
            (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))))] at hε
      rw [hε]
      simp only [Scheme.Hom.appLE_eq_app,
        Scheme.IdealSheafData.sheafι_app_sectionMk]
      rfl
    have stepA : (I.comap I.blowUpπ).sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
          ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
            (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
              (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                ((I.sections_eq_ideal U).symm ▸ m.2)))) =
        ((I.pullbackSheafHom I.blowUpπ) ≫ (I.comap I.blowUpπ).sheafι).app
          (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) :=
      (AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply _ _ _ _).symm
    have stepB : ((I.pullbackSheafHom I.blowUpπ) ≫
          (I.comap I.blowUpπ).sheafι).app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) =
        (((pback I.blowUpπ).map I.sheafι) ≫
          (pullbackObjUnitIso I.blowUpπ).hom).app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) :=
      congrArg (fun φ => φ.app (I.blowUpπ ⁻¹ᵁ U.1)
        (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
          (I.sectionMk (U := U.1) (m : Γ(X, U.1))
            ((I.sections_eq_ideal U).symm ▸ m.2))))
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι I I.blowUpπ)
    have stepC : (((pback I.blowUpπ).map I.sheafι) ≫
          (pullbackObjUnitIso I.blowUpπ).hom).app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))) =
        (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (((pback I.blowUpπ).map I.sheafι).app (I.blowUpπ ⁻¹ᵁ U.1)
            (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
              (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                ((I.sections_eq_ideal U).symm ▸ m.2)))) :=
      AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply _ _ _ _
    have stepD : (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (((pback I.blowUpπ).map I.sheafι).app (I.blowUpπ ⁻¹ᵁ U.1)
            (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl
              (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                ((I.sections_eq_ideal U).symm ▸ m.2)))) =
        (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE (𝟙_ X.Modules) U.1 (I.blowUpπ ⁻¹ᵁ U.1)
            le_rfl
            (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) :=
      congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality I.blowUpπ I.sheaf U.1
        (I.blowUpπ ⁻¹ᵁ U.1) le_rfl I.sheafι _)
    have stepE : (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSectionsLE (𝟙_ X.Modules) U.1 (I.blowUpπ ⁻¹ᵁ U.1)
            le_rfl
            (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) =
        (pullbackObjUnitIso I.blowUpπ).hom.app (I.blowUpπ ⁻¹ᵁ U.1)
          (I.blowUpπ.pullbackSections (𝟙_ X.Modules) U.1
            (I.sheafι.app U.1 (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2)))) :=
      congrArg _ (Scheme.Hom.pullbackSectionsLE_self ..)
    exact stepA.trans (stepB.trans (stepC.trans (stepD.trans (stepE.trans stepF))))
  have hU' : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤
      u ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ U.1) := hU
  have key : ∀ s : Γ(𝟙_ I.blowUp.Modules, I.blowUpπ ⁻¹ᵁ U.1),
      (pullbackObjUnitIso u).hom.app ⊤
        (u.pullbackSectionsLE (𝟙_ I.blowUp.Modules) (I.blowUpπ ⁻¹ᵁ U.1)
          ⊤ hU' s) =
        u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU' s := by
    intro s
    have step1 := congrArg ((pullbackObjUnitIso u).hom.app ⊤)
      (Scheme.Hom.pullbackSectionsLE_apply u (𝟙_ I.blowUp.Modules)
        (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU' s)
    have step2 := (pullbackObjUnitIso u).hom.mapPresheaf.naturality_apply
      (homOfLE hU').op
      (u.pullbackSections (𝟙_ I.blowUp.Modules) (I.blowUpπ ⁻¹ᵁ U.1) s)
    have step3 : (pullbackObjUnitIso u).hom.app (u ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ U.1))
        (u.pullbackSections (𝟙_ I.blowUp.Modules) (I.blowUpπ ⁻¹ᵁ U.1) s) =
        u.app (I.blowUpπ ⁻¹ᵁ U.1) s := by
      have hε :=
        AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε
        (g := u) (U := I.blowUpπ ⁻¹ᵁ U.1) s
      have hs : ∀ {Y : Scheme} (V : Y.Opens) (t : Γ(Y, V)),
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) t =
            t := by
        intro Y V t
        rw [Scheme.Modules.sectionsFunctor_ε]
        rfl
      rw [hs (I.blowUpπ ⁻¹ᵁ U.1) s,
        hs (u ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ U.1)) (u.app (I.blowUpπ ⁻¹ᵁ U.1) s)] at hε
      exact hε
    exact step1.trans (step2.trans
      ((congrArg ((𝟙_ (affineBlowUp (I.ideal U)).Modules).presheaf.map
        (homOfLE hU').op) step3).trans rfl))
  have stepA : ((pback u).map I.exceptionalDivisor.sheafι ≫
        (pullbackObjUnitIso u).hom).app ⊤
        (q.app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
          (I.sectionMk (U := U.1) (m : Γ(X, U.1))
            ((I.sections_eq_ideal U).symm ▸ m.2)))) =
      (pullbackObjUnitIso u).hom.app ⊤
        (((pback u).map I.exceptionalDivisor.sheafι).app ⊤
          (q.app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))))) :=
    AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply _ _ _ _
  have stepB : (pullbackObjUnitIso u).hom.app ⊤
        (((pback u).map I.exceptionalDivisor.sheafι).app ⊤
          (q.app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
            (I.sectionMk (U := U.1) (m : Γ(X, U.1))
              ((I.sections_eq_ideal U).symm ▸ m.2))))) =
      (pullbackObjUnitIso u).hom.app ⊤
        (((pback u).map I.exceptionalDivisor.sheafι).app ⊤
          (u.pullbackSectionsLE I.exceptionalDivisor.sheaf (I.blowUpπ ⁻¹ᵁ U.1)
            ⊤ hU
            ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
              (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
                le_rfl
                (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                  ((I.sections_eq_ideal U).symm ▸ m.2)))))) :=
    congrArg (fun t => (pullbackObjUnitIso u).hom.app ⊤
      (((pback u).map I.exceptionalDivisor.sheafι).app ⊤ t)) hqsec
  have stepC : (pullbackObjUnitIso u).hom.app ⊤
        (((pback u).map I.exceptionalDivisor.sheafι).app ⊤
          (u.pullbackSectionsLE I.exceptionalDivisor.sheaf (I.blowUpπ ⁻¹ᵁ U.1)
            ⊤ hU
            ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
              (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
                le_rfl
                (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                  ((I.sections_eq_ideal U).symm ▸ m.2)))))) =
      (pullbackObjUnitIso u).hom.app ⊤
        (u.pullbackSectionsLE (𝟙_ I.blowUp.Modules) (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU
          (I.exceptionalDivisor.sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
            ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
              (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
                le_rfl
                (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                  ((I.sections_eq_ideal U).symm ▸ m.2)))))) :=
    congrArg ((pullbackObjUnitIso u).hom.app ⊤)
      (Scheme.Hom.pullbackSectionsLE_naturality u
        I.exceptionalDivisor.sheaf (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU
        I.exceptionalDivisor.sheafι _)
  have stepD : (pullbackObjUnitIso u).hom.app ⊤
        (u.pullbackSectionsLE (𝟙_ I.blowUp.Modules) (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU
          (I.exceptionalDivisor.sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
            ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
              (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
                le_rfl
                (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                  ((I.sections_eq_ideal U).symm ▸ m.2)))))) =
      u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU'
        (I.exceptionalDivisor.sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
          ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
            (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
              le_rfl
              (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                ((I.sections_eq_ideal U).symm ▸ m.2))))) :=
    key _
  have stepE : u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU'
        (I.exceptionalDivisor.sheafι.app (I.blowUpπ ⁻¹ᵁ U.1)
          ((I.pullbackSheafHom I.blowUpπ).app (I.blowUpπ ⁻¹ᵁ U.1)
            (I.blowUpπ.pullbackSectionsLE I.sheaf U.1 (I.blowUpπ ⁻¹ᵁ U.1)
              le_rfl
              (I.sectionMk (U := U.1) (m : Γ(X, U.1))
                ((I.sections_eq_ideal U).symm ▸ m.2))))) =
      u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU'
        (I.blowUpπ.appLE U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl (m : Γ(X, U.1))) :=
    congrArg (u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU') hιw
  have hlast : u.appLE (I.blowUpπ ⁻¹ᵁ U.1) ⊤ hU'
        (I.blowUpπ.appLE U.1 (I.blowUpπ ⁻¹ᵁ U.1) le_rfl (m : Γ(X, U.1))) =
      f.appLE U.1 ⊤ hU (m : Γ(X, U.1)) := by
    exact ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE u I.blowUpπ U.1 (I.blowUpπ ⁻¹ᵁ U.1) ⊤
        le_rfl hU') (m : Γ(X, U.1))
  have hF0 := exceptional_rees_quotient_affine_hF I U hU (m : Γ(X, U.1))
  rw [hπ] at hF0
  exact stepA.trans (stepB.trans (stepC.trans (stepD.trans (stepE.trans
    (hlast.trans hF0)))))

end HodgeAtoms
