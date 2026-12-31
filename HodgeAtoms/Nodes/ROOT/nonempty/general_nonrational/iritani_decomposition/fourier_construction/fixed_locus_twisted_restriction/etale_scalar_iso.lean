module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.scheme_section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_scalar.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.SheafOfModules (unitHomEquivOfIsTerminal comp_val_app_one)
namespace HodgeAtoms.Stack

local notation "ring(" V ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack V)))
local notation "term(" V ")" => schemeEtaleObjIdentityIsTerminal V
local notation "unit(" V ")" => SheafOfModules.unit ring(V)

/-- Multiplication by a regular function acts by its given value on sections
and pulls back to an isomorphism wherever that function becomes a unit. -/
theorem bigJFixed_etale_scalar_iso {V : Scheme.{0}} (hV : IsDeligneMumford (schemeStack V))
    (M : DifferentialStackModules (schemeStack V)) (t : Γ(V,⊤)) :
    ∃ σ : M ⟶ M, (∀ x : M.val.obj (op (schemeEtaleObj V (𝟙 V))),
      σ.val.app (op (schemeEtaleObj V (𝟙 V))) x = schemeEtaleRingEquiv V (𝟙 V) t • x) ∧
      ∀ {W : Scheme.{0}} (r : W ⟶ V) (hW : IsDeligneMumford (schemeStack W)),
        IsUnit (r.appTop t) → IsIso ((dmModulePullback (schemeStackMap r) hV hW).map σ) := by
  have value {W : Scheme.{0}} (r : W ⟶ V) :
      unitHomEquivOfIsTerminal term(W) unit(W) (dmSchemeSectionEndo (schemeStackMap r) t) =
        schemeEtaleRingEquiv W (𝟙 W) (r.appTop t) := by
    exact (dmSchemeSectionEndo_unitHomEquiv_val (schemeStackMap r) t (op (schemeEtaleObj W (𝟙 W)))).trans
      ((congrArg _ (dmSchemeSection_chart_val r t)).trans (schemeEtaleRingEquiv_apply W _ _).symm)
  have comm {C : Type 2} [Category.{1} C] [MonoidalCategory C] (N : C)
      (s : 𝟙_ C ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ N) :
      f ≫ (λ_ N).inv ≫ (s ▷ N) ≫ (λ_ N).hom = s ≫ f := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      unitors_equal, rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  let s := dmSchemeSectionEndo (schemeStackMap (𝟙 V)) t
  refine ⟨(λ_ M).inv ≫ (s ▷ M) ≫ (λ_ M).hom, ?_, ?_⟩
  · intro x
    obtain ⟨f,rfl⟩ := (unitHomEquivOfIsTerminal term(V) M).surjective x
    have h := value (𝟙 V)
    rw [Scheme.Hom.id_appTop] at h
    change unitHomEquivOfIsTerminal term(V) M (f ≫ (λ_ M).inv ≫ (s ▷ M) ≫ (λ_ M).hom) = _
    erw [comm (C := DifferentialStackModules (schemeStack V)) M s f]
    exact (comp_val_app_one (A := schemeEtaleObj V (𝟙 V)) M s f).trans (congrArg (· • _) h)
  · intro W r hW ht
    dsimp only [s]
    erw [dmModulePullback_map_dmSchemeSectionEndo (schemeStackMap r) hV hW (schemeStackMap (𝟙 V)) t M, ← schemeStackMap_comp_eq, Category.comp_id]
    let e : (unit(W) ⟶ unit(W)) ≃ (ring(W)).obj.obj (op (schemeEtaleObj W (𝟙 W))) :=
      unitHomEquivOfIsTerminal term(W) unit(W)
    let a := dmSchemeSectionEndo (schemeStackMap r) t
    have hv : e a = schemeEtaleRingEquiv W (𝟙 W) (r.appTop t) := value r
    have hu : IsUnit (e a) := hv.symm ▸ ht.map (schemeEtaleRingEquiv W (𝟙 W))
    obtain ⟨u,hu⟩ := hu
    let b := e.symm (↑(u⁻¹))
    have hb : e b = ↑(u⁻¹) := e.apply_symm_apply _
    have mul (p q : unit(W) ⟶ unit(W)) : e (p ≫ q) = e p * e q :=
      comp_val_app_one (A := schemeEtaleObj W (𝟙 W)) unit(W) p q
    have one : e (𝟙 _) = 1 := rfl
    have : IsIso a := by
      refine ⟨b,e.injective ?_,e.injective ?_⟩
      · rw [mul, hb, ← hu, one, Units.mul_inv]
      · rw [mul, hb, ← hu, one, Units.inv_mul]
    infer_instance

end HodgeAtoms.Stack
