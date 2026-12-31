module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.iso_change_natural
import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- Changing both the source and the target monoidal closed structures changes
the internal-dual comparison by conjugation with the uniqueness bridges. -/
theorem monoidalInternalDualComparison_changeClosed
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (cC₁ cC₂ : MonoidalClosed C) (cD₁ cD₂ : MonoidalClosed D)
    (F : C ⥤ D) [F.Monoidal] (P : C) :
    F.map ((monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P)) ≫
        @monoidalInternalDualComparison C D _ _ _ _ cC₂ cD₂ F _ P =
      @monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
        (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op (F.obj P)) := by
  letI := cC₂
  letI := cD₂
  let canonicalComparison :=
    @monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P
  let sourceAdj := letI := cC₁; ihom.adjunction P
  let targetAdj := letI := cD₁; ihom.adjunction (F.obj P)
  let sourceIso := sourceAdj.rightAdjointUniq (ihom.adjunction P)
  let targetIso := targetAdj.rightAdjointUniq (ihom.adjunction (F.obj P))
  have sourceEvaluation :
      P ◁ sourceIso.hom.app (𝟙_ C) ≫ (ihom.ev P).app (𝟙_ C) =
        sourceAdj.counit.app (𝟙_ C) :=
    sourceAdj.rightAdjointUniq_hom_app_counit _ _
  have targetEvaluation :
      F.obj P ◁ targetIso.hom.app (𝟙_ D) ≫ (ihom.ev (F.obj P)).app (𝟙_ D) =
        targetAdj.counit.app (𝟙_ D) :=
    targetAdj.rightAdjointUniq_hom_app_counit _ _
  have canonicalEvaluation :
      F.obj P ◁ canonicalComparison ≫ targetAdj.counit.app (𝟙_ D) =
        Functor.LaxMonoidal.μ F P (letI := cC₁; (ihom P).obj (𝟙_ C)) ≫
          F.map (sourceAdj.counit.app (𝟙_ C)) ≫
          Functor.OplaxMonoidal.η F := by
    letI := cC₁
    letI := cD₁
    exact F.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev P
  have comparisonEvaluation :
      F.obj P ◁ (@monoidalInternalDualComparison C D _ _ _ _ cC₂ cD₂ F _ P) ≫
          (ihom.ev (F.obj P)).app (𝟙_ D) =
        Functor.LaxMonoidal.μ F P ((ihom P).obj (𝟙_ C)) ≫
          F.map ((ihom.ev P).app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F :=
    F.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev P
  have hsource : (monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P) =
      (monoidalClosedIhomFlipUnitComponent cC₁ cC₂ (op P)).hom := by
    rw [← Iso.app_hom, monoidalClosedIhomFlipUnitIsoChange_app]
  have htarget : (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op (F.obj P)) =
      (monoidalClosedIhomFlipUnitComponent cD₁ cD₂ (op (F.obj P))).hom := by
    rw [← Iso.app_hom, monoidalClosedIhomFlipUnitIsoChange_app]
  have hsource_eq : (monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P) =
      sourceIso.hom.app (𝟙_ C) := by
    apply uncurry_injective
    rw [uncurry_eq, uncurry_eq, sourceEvaluation]
    rw [hsource, monoidalClosedIhomFlipUnitComponent_hom_ev cC₁ cC₂ (op P)]
    rfl
  have htarget_eq :
      (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op (F.obj P)) =
        targetIso.hom.app (𝟙_ D) := by
    apply uncurry_injective
    rw [uncurry_eq, uncurry_eq, targetEvaluation]
    rw [htarget, monoidalClosedIhomFlipUnitComponent_hom_ev cD₁ cD₂ (op (F.obj P))]
    rfl
  rw [hsource_eq, htarget_eq]
  apply uncurry_injective
  simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
  rw [comparisonEvaluation]
  have hnat := Functor.LaxMonoidal.μ_natural_right_assoc (F := F) (X' := P)
    (f := sourceIso.hom.app (𝟙_ C))
    (h := F.map ((ihom.ev P).app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F)
  rw [hnat]
  rw [← F.map_comp_assoc, sourceEvaluation, targetEvaluation, canonicalEvaluation]

/-- Naturality corollary: postcomposing the internal-dual comparison by a map
out of `F.obj P` is compatible with the target closed-structure bridge. -/
theorem monoidalInternalDualComparison_changeClosed_comp
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (cC₁ cC₂ : MonoidalClosed C) (cD₁ cD₂ : MonoidalClosed D)
    (F : C ⥤ D) [F.Monoidal] (P : C) {Y : D} (ψ : Y ⟶ F.obj P) :
    (@monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
        ((@MonoidalClosed.internalHom D _ _ cD₁).flip.obj (𝟙_ D)).map ψ.op) ≫
      (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op Y) =
    F.map ((monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P)) ≫
      (@monoidalInternalDualComparison C D _ _ _ _ cC₂ cD₂ F _ P ≫
        ((@MonoidalClosed.internalHom D _ _ cD₂).flip.obj (𝟙_ D)).map ψ.op) := by
  have hnat := monoidalClosedIhomFlipUnitIsoChange_natural cD₁ cD₂ ψ.op
  calc
    (@monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
        ((@MonoidalClosed.internalHom D _ _ cD₁).flip.obj (𝟙_ D)).map ψ.op) ≫
        (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op Y)
      = @monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
          ((((@MonoidalClosed.internalHom D _ _ cD₁).flip.obj (𝟙_ D)).map ψ.op) ≫
            (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op Y)) := by
        rw [Category.assoc]
    _ = @monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
          ((monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op (F.obj P)) ≫
            ((@MonoidalClosed.internalHom D _ _ cD₂).flip.obj (𝟙_ D)).map ψ.op) := by
        rw [hnat]
    _ = (@monoidalInternalDualComparison C D _ _ _ _ cC₁ cD₁ F _ P ≫
          (monoidalClosedIhomFlipUnitIsoChange cD₁ cD₂).hom.app (op (F.obj P))) ≫
            ((@MonoidalClosed.internalHom D _ _ cD₂).flip.obj (𝟙_ D)).map ψ.op := by
        rw [Category.assoc]
    _ = (F.map ((monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P)) ≫
          @monoidalInternalDualComparison C D _ _ _ _ cC₂ cD₂ F _ P) ≫
            ((@MonoidalClosed.internalHom D _ _ cD₂).flip.obj (𝟙_ D)).map ψ.op := by
        rw [← monoidalInternalDualComparison_changeClosed cC₁ cC₂ cD₁ cD₂ F P]
    _ = F.map ((monoidalClosedIhomFlipUnitIsoChange cC₁ cC₂).hom.app (op P)) ≫
          (@monoidalInternalDualComparison C D _ _ _ _ cC₂ cD₂ F _ P ≫
            ((@MonoidalClosed.internalHom D _ _ cD₂).flip.obj (𝟙_ D)).map ψ.op) := by
        rw [Category.assoc]

end HodgeAtoms.Stack
