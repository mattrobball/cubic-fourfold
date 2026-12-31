module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The étale ringed-topos two-cell comparison sends vertical composites of invertible
2-cells of Deligne–Mumford stack morphisms to the vertical composite of the comparisons. -/
theorem etaleRingedToposTwoCellIso_trans
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (a : f ≅ g) (b : g ≅ k) :
    etaleRingedToposTwoCellIso hX hY (a ≪≫ b) =
      RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hX hY a)
        (etaleRingedToposTwoCellIso hX hY b) := by
  obtain ⟨βa, hβa, ha⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY a
  obtain ⟨βb, hβb, hb⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY b
  obtain ⟨βab, hβab, hab⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY (a ≪≫ b)
  have hβ : βab = βa ≪≫ βb := by
    apply Iso.ext
    apply NatTrans.ext
    funext V
    ext W s
    cases W with | op W =>
    have h1 := hβab V W s
    have h2 := hβa V W s
    have h3 := hβb V W (((βa.hom.app V).hom.app (op W)) s)
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2]
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact (Category.assoc _ _ _).symm
  apply RingedToposMorphism.Iso.ext
  rw [hab]
  change RingedToposMorphism.geometricIsoFromInverseImage _ =
    RingedToposMorphism.geometricIsoFromInverseImage
      ((etaleRingedToposTwoCellIso hX hY a).toGeometricIso.alpha ≪≫
        (etaleRingedToposTwoCellIso hX hY b).toGeometricIso.alpha)
  rw [ha, hb]
  apply congrArg RingedToposMorphism.geometricIsoFromInverseImage
  apply Iso.ext
  change Functor.whiskerLeft _ (uliftYoneda.{u + 1}.lan.map βab.hom) =
    Functor.whiskerLeft _ (uliftYoneda.{u + 1}.lan.map βa.hom) ≫
      Functor.whiskerLeft _ (uliftYoneda.{u + 1}.lan.map βb.hom)
  rw [← Functor.whiskerLeft_comp, ← Functor.map_comp, hβ]
  rfl

end HodgeAtoms.Stack
