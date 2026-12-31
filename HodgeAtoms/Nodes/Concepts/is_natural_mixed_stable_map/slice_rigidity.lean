module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

/-- Along a fixed arrow, the comparison with the total category over the slice
preserves and reflects rigidity of vertical automorphisms. -/
theorem sliceExtension_vertical_rigid {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})
    {x y : (sliceExtension F).CoGrothendieck} (s : x ⟶ y) :
    let J := sliceExtensionTotalComparison F
    (∀ i : y ≅ y, i.hom.base = 𝟙 _ → s ≫ i.hom = s → i.hom = 𝟙 _) ↔
    (∀ i : J.obj y ≅ J.obj y, i.hom.base = 𝟙 _ → J.map s ≫ i.hom = J.map s → i.hom = 𝟙 _) := by
  intro J
  have : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  have base (f : y ⟶ y) : f.base = 𝟙 _ ↔ (J.map f).base = 𝟙 _ := by
    have h := sliceExtensionTotalComparison_map_base_left F f
    change eqToHom y.fiber.2.symm ≫ (J.map f).base.left ≫ eqToHom y.fiber.2 = f.base at h
    rw [← h]
    constructor
    · intro e
      apply Over.OverMorphism.ext
      apply (cancel_mono (eqToHom y.fiber.2)).mp
      apply (cancel_epi (eqToHom y.fiber.2.symm)).mp
      refine e.trans ?_
      change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    · intro e
      rw [e]
      change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = _
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  constructor
  · intro h i hi hs
    let j := J.preimageIso i
    have hj : J.map j.hom = i.hom := J.map_preimage _
    have a : j.hom.base = 𝟙 _ := (base _).mpr (by rw [hj, hi])
    have b : s ≫ j.hom = s := J.map_injective (by rw [Functor.map_comp, hj, hs])
    rw [← hj, h j a b, J.map_id]
  · intro h i hi hs
    have a := h (J.mapIso i) ((base _).mp hi) (by
      change J.map s ≫ J.map i.hom = _
      rw [← Functor.map_comp, hs])
    apply J.map_injective
    rw [J.map_id]
    exact a

end HodgeAtoms.Stack
