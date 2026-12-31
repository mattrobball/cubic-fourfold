module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_rees_quotient_affine_key
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_rees_quotient_affine_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_rees_quotient_affine_monomial
public import Oka.AlgebraicGeometry.Modules.CocycleTwist
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import Hironaka.Scheme.BlowUp.Glue.Global

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- On each affine open of the base, the restriction of the exceptional ideal sheaf of a
blowup is identified with the degree-one Rees twist, and the canonical quotient from the
pulled-back center ideal sends each section to its homogeneous degree-one class. -/
@[blueprint "exceptional_rees_quotient_affine"]
theorem exceptional_rees_quotient_affine {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    let u := Scheme.IdealSheafData.blowUp.ι I U
    let f := u ≫ I.blowUpπ
    let q := (pullbackComp u I.blowUpπ).inv.app I.sheaf ≫
      (pback u).map (I.pullbackSheafHom I.blowUpπ)
    ∃ (hU : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤ f ⁻¹ᵁ U.1)
        (e : (pback u).obj I.exceptionalDivisor.sheaf ≅
          Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1),
      ∀ m : I.ideal U,
        let s := I.sectionMk (U := U.1) m.1 ((I.sections_eq_ideal U).symm ▸ m.2)
        (q ≫ e.hom).app ⊤ (f.pullbackSectionsLE I.sheaf U.1 ⊤ hU s) =
          Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
            ⟨reesAlgebra.degreeOne (I := I.ideal U) m, reesAlgebra.degreeOne_mem m⟩ := by
  intro u f q
  obtain ⟨isoE, hchart⟩ := exceptional_rees_quotient_affine_key I U
  have hcomapι : I.exceptionalDivisor.comap u =
      affineBlowUp.exceptionalIdeal (I.ideal U) :=
    Scheme.IdealSheafData.blowUp.comap_exceptionalDivisor_ι I U
  letI : IsIso (I.exceptionalDivisor.pullbackSheafHom u) := inferInstance
  set e : (pback u).obj I.exceptionalDivisor.sheaf ≅
      Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1 :=
    asIso (I.exceptionalDivisor.pullbackSheafHom u) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≪≫ isoE with he_def
  have hU : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤ f ⁻¹ᵁ U.1 := by
    have hcomp : f = (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv) ≫ U.1.ι :=
      Scheme.IdealSheafData.blowUp.ι_π I U
    rw [hcomp]
    simp [Scheme.Opens.ι_preimage_self]
  refine ⟨hU, e, ?_⟩
  intro m
  -- The comparison map `𝒪(1) ⟶ 𝒪` and its compatibility with `e`.
  have n1 : eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
      (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι =
      (I.exceptionalDivisor.comap u).sheafι := by
    simpa only [eqToHom_refl, Category.comp_id] using
      (eqToHom_naturality (f := Scheme.IdealSheafData.sheaf)
        (g := fun _ ↦ 𝟙_ (affineBlowUp (I.ideal U)).Modules)
        Scheme.IdealSheafData.sheafι hcomapι).symm
  have hαe : e.hom ≫ (isoE.inv ≫
      (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι) =
      (pback u).map I.exceptionalDivisor.sheafι ≫ (pullbackObjUnitIso u).hom := by
    have step1 : e.hom ≫ (isoE.inv ≫
        (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι) =
        I.exceptionalDivisor.pullbackSheafHom u ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
          (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι := by
      have he_hom : e.hom = I.exceptionalDivisor.pullbackSheafHom u ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
            isoE.hom := by
        simp [he_def, eqToIso.hom]
      calc e.hom ≫ (isoE.inv ≫
            (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι)
          = (I.exceptionalDivisor.pullbackSheafHom u ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
                isoE.hom) ≫
              (isoE.inv ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι) := by
            rw [he_hom]
        _ = I.exceptionalDivisor.pullbackSheafHom u ≫
              (eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
                (isoE.hom ≫ (isoE.inv ≫
                  (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι))) :=
            Category.assoc _ _ _
        _ = I.exceptionalDivisor.pullbackSheafHom u ≫
              (eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
                ((isoE.hom ≫ isoE.inv) ≫
                  (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι)) :=
            congrArg _ (congrArg _ (Category.assoc _ _ _).symm)
        _ = I.exceptionalDivisor.pullbackSheafHom u ≫
              (eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
                (𝟙 _ ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι)) :=
            congrArg (I.exceptionalDivisor.pullbackSheafHom u ≫ ·)
              (congrArg (eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫ ·)
                (congrArg (· ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι)
                  isoE.hom_inv_id))
        _ = I.exceptionalDivisor.pullbackSheafHom u ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫
                (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι :=
            congrArg (I.exceptionalDivisor.pullbackSheafHom u ≫ ·)
              (congrArg (eqToHom (congrArg Scheme.IdealSheafData.sheaf hcomapι) ≫ ·)
                (Category.id_comp _))
    rw [step1, n1, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  set α : Proj.twistingSheaf (reesAlgebra.grading (I.ideal U)) 1 ⟶
      𝟙_ (affineBlowUp (I.ideal U)).Modules :=
    isoE.inv ≫ (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι with hαdef
  set x := f.pullbackSectionsLE I.sheaf U.1 ⊤ hU
    (I.sectionMk (U := U.1) m.1 ((I.sections_eq_ideal U).symm ▸ m.2))
  set t := Proj.toTwistingSheaf (reesAlgebra.grading (I.ideal U)) (j := 1) rfl ⊤
    ⟨reesAlgebra.degreeOne (I := I.ideal U) m, reesAlgebra.degreeOne_mem m⟩
  have hinv_inj : Function.Injective (isoE.inv.app ⊤) :=
    Function.LeftInverse.injective (g := isoE.hom.app ⊤) (fun y => by
      rw [← AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply, Iso.inv_hom_id]
      rfl)
  have hinj : Function.Injective (α.app ⊤) := by
    have hcomp : α.app ⊤ =
        (affineBlowUp.exceptionalIdeal (I.ideal U)).sheafι.app ⊤ ∘ isoE.inv.app ⊤ :=
      funext fun y => by
        rw [hαdef, AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply]
        rfl
    rw [hcomp]
    exact (AlgebraicGeometry.Scheme.IdealSheafData.sheafι_app_injective
      (affineBlowUp.exceptionalIdeal (I.ideal U)) ⊤).comp hinv_inj
  apply hinj
  -- Under α, both sides reduce to the same Proj.toSpecCoeff section.
  have hleft : α.app ⊤ ((q ≫ e.hom).app ⊤ x) =
      (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appTop
        ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (m : Γ(X, U.1))) := by
    have step1 : α.app ⊤ ((q ≫ e.hom).app ⊤ x) =
        α.app ⊤ (e.hom.app ⊤ (q.app ⊤ x)) :=
      congrArg (α.app ⊤) (AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply q e.hom ⊤ x)
    have step2 : α.app ⊤ (e.hom.app ⊤ (q.app ⊤ x)) =
        (e.hom ≫ α).app ⊤ (q.app ⊤ x) :=
      (AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply e.hom α ⊤ (q.app ⊤ x)).symm
    have step3 : (e.hom ≫ α).app ⊤ (q.app ⊤ x) =
        ((pback u).map I.exceptionalDivisor.sheafι ≫
          (pullbackObjUnitIso u).hom).app ⊤ (q.app ⊤ x) := by
      simp only [hαdef] at hαe
      rw [hαe]
    exact (step1.trans step2).trans (step3.trans
      (exceptional_rees_quotient_affine_pullback I U hU m))
  have hright : α.app ⊤ t =
      (Proj.toSpecCoeff (reesAlgebra.grading (I.ideal U))).appTop
        ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv (m : Γ(X, U.1))) :=
    exceptional_rees_quotient_affine_monomial I U isoE hchart m
  exact hleft.trans hright.symm

end HodgeAtoms
