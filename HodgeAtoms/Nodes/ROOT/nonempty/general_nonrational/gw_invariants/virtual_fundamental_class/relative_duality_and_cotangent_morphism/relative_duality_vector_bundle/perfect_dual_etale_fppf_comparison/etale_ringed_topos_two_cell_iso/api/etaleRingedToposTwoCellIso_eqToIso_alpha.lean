module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The inverse-image part of the étale ringed-topos two-cell comparison of the
identification induced by an equality of stack morphisms is the identification of
inverse-image functors induced by the equality. -/
theorem etaleRingedToposTwoCellIso_eqToIso_alpha
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (h : f = g) :
    (etaleRingedToposTwoCellIso hX hY (eqToIso h)).toGeometricIso.alpha =
      eqToIso (congrArg
        (fun φ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
          (inducedEtaleRingedToposMorphism φ hX hY).geometric.L) h) := by
  subst h
  obtain ⟨β, hβ, hGeo⟩ :=
    etaleRingedToposTwoCellIso_toGeometricIso hX hY (eqToIso (rfl : f = f))
  have hβrefl : β = Iso.refl _ := by
    apply Iso.ext
    ext V W s
    change (ConcreteCategory.hom ((β.hom.app V).hom.app (op W.unop))) s = s
    rw [hβ V W.unop s]
    obtain ⟨φ, η⟩ := s
    congr 1
    apply Iso.ext
    simp
    exact CategoryTheory.Category.comp_id _
  have halpha :
      (etaleRingedToposTwoCellIso hX hY (eqToIso (rfl : f = f))).toGeometricIso.alpha =
        Functor.isoWhiskerLeft
          (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
          (uliftYoneda.{u + 1}.lan.mapIso β) := by
    rw [hGeo]
    exact (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  rw [halpha, hβrefl]
  simp only [CategoryTheory.Functor.mapIso_refl, CategoryTheory.Functor.isoWhiskerLeft_refl]
  rfl

end HodgeAtoms.Stack
