module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.scheme_pairing
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_evaluation

import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_hom
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.carrier_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- On an affine test the carrier of the dual bundle is the module
dual of the carrier, with the scheme evaluation formula. -/
theorem coneSpecialization_carrierDual {Z : StackInGroupoids.{0}}
    (N : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck)
    [IsAffine y.base] :
    ∃ l : ↥((stackFiniteLocallyFree_dual N).carrier.val.obj (op y)) ≃ₗ[Γ(y.base, ⊤)]
        Module.Dual Γ(y.base, ⊤) (N.carrier.val.obj (op y)),
      ∀ s t, l s t = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (((N.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))) ⊗ₘ
        (((stackFiniteLocallyFree_dual N).pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app ((stackFiniteLocallyFree_dual N).pullback y).obj).val.app (op ⊤)
          (((stackFiniteLocallyFree_dual N).pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)))) ≫ flfEval (N.pullback y)) := by
  obtain ⟨τ, hτ, τa, τs, τn⟩ := exists_carrier_section_hom_equiv_eval N
  obtain ⟨σ, hσ, σa, σs, σn⟩ := exists_ofTrans_section_hom_equiv_eval
    (fun y => (N.pullback y).dual)
    (fun f => FiniteLocallyFreeSheaf.pullbackDualIso f.base (N.pullback _) ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans N f).op).symm)
    (stackFiniteLocallyFree_dual_trans_id N)
    (fun f g => stackFiniteLocallyFree_dual_trans_comp N f g)
  let E := N.pullback y
  let q : (𝟙_ y.base.Modules ⟶ E.dual.obj) → (E.obj ⟶ 𝟙_ y.base.Modules) := fun s =>
    (ρ_ E.obj).inv ≫ E.obj ◁ s ≫ flfEval E
  have hq : Function.Bijective q := by
    constructor
    · intro s s' h
      apply flf_dual_hom_ext E
      exact (cancel_epi (ρ_ E.obj).inv).mp h
    · intro h
      refine ⟨MonoidalClosed.curry ((ρ_ E.obj).hom ≫ h) ≫
        eqToHom (FiniteLocallyFreeSheaf.dual_obj E).symm, ?_⟩
      have hdef : ∀ s, q s = (ρ_ E.obj).inv ≫ E.obj ◁ s ≫ flfEval E := fun _ => rfl
      rw [hdef, Iso.inv_comp_eq, flfEval_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have : E.obj.IsLocallyFree := E.property.1
  obtain ⟨e,he⟩ := coneSpecialization_affineHom E.obj (𝟙_ y.base.Modules)
  let b : ↥(N.carrier.val.obj (op y)) ≃ₗ[Γ(y.base, ⊤)] Γ(E.obj, ⊤) :=
    { (τ y).trans E.obj.unitHomEquivTop with
      map_add' := τa y
      map_smul' := τs y }
  let c : (Γ(E.obj, ⊤) →ₗ[Γ(y.base, ⊤)] Γ(𝟙_ y.base.Modules, ⊤)) ≃ₗ[Γ(y.base, ⊤)]
      Module.Dual Γ(y.base, ⊤) (N.carrier.val.obj (op y)) :=
    b.symm.arrowCongr (LinearEquiv.refl _ _)
  let l := (((σ y).trans (Equiv.ofBijective q hq)).trans e).trans c.toEquiv
  obtain ⟨p,hp,pa,_,ps,_⟩ := exists_dual_carrier_pairing_eval N
  have hl (s t) : l s t = p y s t := by
    change e (q (σ y s)) (E.obj.unitHomEquivTop (τ y t)) = _
    erw [he, hp, ← hτ, ← hσ, flfEval_sections_eq_comp_left, Scheme.Modules.unitHomEquivTop_comp]
  refine ⟨{ l with
    map_add' := fun a b => LinearMap.ext fun t => ?_
    map_smul' := fun r a => LinearMap.ext fun t => ?_ }, fun s t => (hl s t).trans (hp y s t)⟩
  · erw [LinearMap.add_apply, hl, hl, hl]
    exact pa y a b t
  · erw [LinearMap.smul_apply, hl, hl]
    exact ps y r a t
end HodgeAtoms.Stack
