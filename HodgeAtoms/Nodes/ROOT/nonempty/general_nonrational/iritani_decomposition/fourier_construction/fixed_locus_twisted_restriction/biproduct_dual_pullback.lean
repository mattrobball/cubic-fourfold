module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- **The duals of the idempotents of a sum add up to the identity.** -/
theorem bigJFixed_complexDual_total {M : StackInGroupoids.{0}} {n : ℕ} (Z : Fin n → D[M]) :
    ∑ j, complexDualMap (biproduct.π Z j ≫ biproduct.ι Z j) = 𝟙 (complexDual (⨁ Z)) := by
  obtain ⟨e, h₁, h₂⟩ := bigJFixed_complexDual_sum Z
  have a : ∀ j, complexDualMap (biproduct.ι Z j) =
      e.inv ≫ biproduct.π (fun j => complexDual (Z j)) j := fun j => by
    rw [← h₂ j, Iso.inv_hom_id_assoc]
  have key : ∀ j, complexDualMap (biproduct.π Z j ≫ biproduct.ι Z j) =
      e.inv ≫ (biproduct.π (fun j => complexDual (Z j)) j ≫
        biproduct.ι (fun j => complexDual (Z j)) j) ≫ e.hom := fun j => by
    rw [complexDualMap_comp, a j, ← h₁ j]
    simp only [Category.assoc]
  calc ∑ j, complexDualMap (biproduct.π Z j ≫ biproduct.ι Z j)
      = ∑ j, e.inv ≫ (biproduct.π (fun j => complexDual (Z j)) j ≫
        biproduct.ι (fun j => complexDual (Z j)) j) ≫ e.hom :=
        Finset.sum_congr rfl (fun j _ => key j)
    _ = e.inv ≫ (∑ j, biproduct.π (fun j => complexDual (Z j)) j ≫
        biproduct.ι (fun j => complexDual (Z j)) j) ≫ e.hom := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 _ := by rw [biproduct.total, Category.id_comp, Iso.inv_hom_id]

/-- **Pullback commutes with the dual of a finite sum.** If the map from the pullback of the
dual to the dual of the pullback is an isomorphism for each complex of a finite family, it is
one for their direct sum. -/
theorem bigJFixed_biproduct_dualPullback {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (g : StackInGroupoids.Hom N M) {n : ℕ} (Z : Fin n → D[M])
    (h : ∀ j, IsIso (dualPullback hM hN g (Z j))) : IsIso (dualPullback hM hN g (⨁ Z)) := by
  let Fg := dmStackDerivedPullback g hM hN
  have _ : Fg.Additive := dmStackDerivedPullback_additive g hM hN
  have nι := fun j => dualPullback_naturality hM hN g (biproduct.ι Z j)
  have nπ := fun j => dualPullback_naturality hM hN g (biproduct.π Z j)
  have tot₁ : ∑ j, Fg.map (complexDualMap (biproduct.ι Z j)) ≫
      Fg.map (complexDualMap (biproduct.π Z j)) = 𝟙 (Fg.obj (complexDual (⨁ Z))) := by
    have e₁ : ∀ j, Fg.map (complexDualMap (biproduct.ι Z j)) ≫
        Fg.map (complexDualMap (biproduct.π Z j)) =
        Fg.map (complexDualMap (biproduct.π Z j ≫ biproduct.ι Z j)) := fun j => by
      rw [← Fg.map_comp, ← complexDualMap_comp]
    rw [Finset.sum_congr rfl (fun j _ => e₁ j), ← Functor.map_sum, bigJFixed_complexDual_total,
      Fg.map_id]
  have tot₂ : ∑ j, complexDualMap (Fg.map (biproduct.ι Z j)) ≫
      complexDualMap (Fg.map (biproduct.π Z j)) = 𝟙 (complexDual (Fg.obj (⨁ Z))) := by
    let a : Fg.obj (⨁ Z) ⟶ ⨁ fun j => Fg.obj (Z j) :=
      biproduct.lift fun j => Fg.map (biproduct.π Z j)
    let b : (⨁ fun j => Fg.obj (Z j)) ⟶ Fg.obj (⨁ Z) :=
      biproduct.desc fun j => Fg.map (biproduct.ι Z j)
    have aπ : ∀ j, a ≫ biproduct.π (fun j => Fg.obj (Z j)) j = Fg.map (biproduct.π Z j) :=
      fun j => biproduct.lift_π _ _
    have ιb : ∀ j, biproduct.ι (fun j => Fg.obj (Z j)) j ≫ b = Fg.map (biproduct.ι Z j) :=
      fun j => biproduct.ι_desc _ _
    have hab : a ≫ b = 𝟙 _ := by
      rw [biproduct.lift_desc, Finset.sum_congr rfl (fun j _ => (Fg.map_comp _ _).symm),
        ← Functor.map_sum, biproduct.total, Fg.map_id]
    have e₂ : ∀ j, complexDualMap (Fg.map (biproduct.ι Z j)) ≫
        complexDualMap (Fg.map (biproduct.π Z j)) =
        complexDualMap b ≫ complexDualMap (biproduct.π (fun j => Fg.obj (Z j)) j ≫
          biproduct.ι (fun j => Fg.obj (Z j)) j) ≫ complexDualMap a := fun j => by
      rw [← complexDualMap_comp, ← complexDualMap_comp, ← complexDualMap_comp]
      congr 1
      rw [Category.assoc, Category.assoc, ιb j, ← Category.assoc, aπ j]
    rw [Finset.sum_congr rfl (fun j _ => e₂ j), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      bigJFixed_complexDual_total, Category.id_comp, ← complexDualMap_comp, hab, complexDualMap_id]
  refine ⟨∑ j, complexDualMap (Fg.map (biproduct.ι Z j)) ≫ inv (dualPullback hM hN g (Z j)) ≫
    Fg.map (complexDualMap (biproduct.π Z j)), ?_, ?_⟩
  · refine (Preadditive.comp_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans tot₁)
    rw [← Category.assoc, ← nι j, Category.assoc, IsIso.hom_inv_id_assoc]
  · refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans tot₂)
    rw [Category.assoc, Category.assoc, nπ j, IsIso.inv_hom_id_assoc]

end HodgeAtoms.Stack
