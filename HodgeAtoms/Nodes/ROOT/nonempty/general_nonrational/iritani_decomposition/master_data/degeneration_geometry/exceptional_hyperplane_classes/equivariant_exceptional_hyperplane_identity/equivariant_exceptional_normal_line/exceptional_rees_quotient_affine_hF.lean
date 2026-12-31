module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- On an affine open of the base, sections pulled back along the blowup
component followed by the blowup projection agree with sections pulled back
along the affine blowup projection from the corresponding spectrum. -/
@[blueprint "exceptional_rees_quotient_affine_hF"]
theorem exceptional_rees_quotient_affine_hF {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens)
    (hU : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤
      (Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ) ⁻¹ᵁ U.1)
    (t : Γ(X, U.1)) :
    (Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ).appLE U.1 ⊤ hU t =
      (affineBlowUp.π (I.ideal U)).appTop
        ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv t) := by
  have hcomp : Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ =
      (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv) ≫ U.1.ι :=
    Scheme.IdealSheafData.blowUp.ι_π I U
  have e1 : (⊤ : U.1.toScheme.Opens) ≤ U.1.ι ⁻¹ᵁ U.1 := by
    simp [Scheme.Opens.ι_preimage_self]
  have e2 : (⊤ : (affineBlowUp (I.ideal U)).Opens) ≤
      (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv) ⁻¹ᵁ ⊤ := le_top
  have hhom : (Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ).appLE U.1 ⊤ hU =
      U.1.ι.appLE U.1 ⊤ e1 ≫
        (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv).appLE ⊤ ⊤ e2 := by
    rw [Scheme.Hom.appLE_comp_appLE]
    congr 2
  calc (Scheme.IdealSheafData.blowUp.ι I U ≫ I.blowUpπ).appLE U.1 ⊤ hU t
      = (U.1.ι.appLE U.1 ⊤ e1 ≫
          (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv).appLE ⊤ ⊤ e2) t := by
        rw [hhom]
    _ = (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv).appLE ⊤ ⊤ e2
          (U.1.ι.appLE U.1 ⊤ e1 t) :=
        ConcreteCategory.comp_apply _ _ _
    _ = (affineBlowUp.π (I.ideal U) ≫ U.2.isoSpec.inv).appTop
          (U.1.topIso.inv t) := by
        congr 1
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        congr 1
    _ = (affineBlowUp.π (I.ideal U)).appTop
          (U.2.isoSpec.inv.appTop (U.1.topIso.inv t)) := by
        rw [Scheme.Hom.comp_appTop]
        exact ConcreteCategory.comp_apply _ _ _
    _ = (affineBlowUp.π (I.ideal U)).appTop
          ((Scheme.ΓSpecIso (.of Γ(X, U.1))).inv t) := by
        congr 1
        have happ := ConcreteCategory.congr_hom
          (IsAffineOpen.isoSpec_inv_appTop (hU := U.2)) (U.1.topIso.inv t)
        rw [happ]
        simp only [ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply U.1.topIso.inv U.1.topIso.hom,
          U.1.topIso.inv_hom_id, ConcreteCategory.id_apply]
        rfl

end HodgeAtoms
