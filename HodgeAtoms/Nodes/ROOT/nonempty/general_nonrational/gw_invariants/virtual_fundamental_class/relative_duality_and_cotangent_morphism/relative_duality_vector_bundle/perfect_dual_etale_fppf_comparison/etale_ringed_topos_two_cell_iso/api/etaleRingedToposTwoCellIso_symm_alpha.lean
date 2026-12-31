module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The inverse-image part of the étale ringed-topos two-cell comparison of the inverse
2-cell is the inverse of the inverse-image part for the original 2-cell. -/
theorem etaleRingedToposTwoCellIso_symm_alpha
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f ≅ g) :
    (etaleRingedToposTwoCellIso hX hY γ.symm).toGeometricIso.alpha =
      (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.symm := by
  obtain ⟨β, hβhom, hβgeo⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY γ
  obtain ⟨β', hβ'hom, hβ'geo⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY γ.symm
  have hβ'eq : β' = β.symm := by
    have hcomp : β'.hom ≫ β.hom = 𝟙 _ := by
      apply NatTrans.ext
      funext V
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      obtain ⟨W0⟩ := W
      ext ⟨φ, η⟩
      have hw : Bicategory.whiskerLeftIso W0.v γ.symm ≪≫ Bicategory.whiskerLeftIso W0.v γ =
          Iso.refl _ := by
        apply Iso.ext
        simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom]
        rw [← Bicategory.whiskerLeft_comp, γ.inv_hom_id, Bicategory.whiskerLeft_id]
      change (ConcreteCategory.hom ((β.hom.app V).hom.app (op W0)))
          ((ConcreteCategory.hom ((β'.hom.app V).hom.app (op W0))) ⟨φ, η⟩) = ⟨φ, η⟩
      rw [hβ'hom V W0 ⟨φ, η⟩]
      refine (hβhom V W0 ⟨φ, η ≪≫ Bicategory.whiskerLeftIso W0.v γ.symm⟩).trans ?_
      refine Sigma.ext rfl (heq_of_eq ?_)
      calc (η ≪≫ Bicategory.whiskerLeftIso W0.v γ.symm) ≪≫ Bicategory.whiskerLeftIso W0.v γ
          = η ≪≫ (Bicategory.whiskerLeftIso W0.v γ.symm ≪≫
              Bicategory.whiskerLeftIso W0.v γ) := Iso.trans_assoc _ _ _
        _ = η := by rw [hw]; exact Iso.trans_refl _
    apply Iso.ext
    show β'.hom = β.inv
    calc β'.hom = β'.hom ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = β'.hom ≫ (β.hom ≫ β.inv) := by rw [β.hom_inv_id]
      _ = (β'.hom ≫ β.hom) ≫ β.inv := (Category.assoc _ _ _).symm
      _ = β.inv := by rw [hcomp, Category.id_comp]
  have halpha' : (etaleRingedToposTwoCellIso hX hY γ.symm).toGeometricIso.alpha =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β') := by
    rw [hβ'geo]
    exact (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  have halpha : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β) := by
    rw [hβgeo]
    exact (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  rw [halpha', halpha, hβ'eq, Functor.mapIso_symm]
  exact (Functor.isoWhiskerLeft_symm _ _).symm

end HodgeAtoms.Stack
