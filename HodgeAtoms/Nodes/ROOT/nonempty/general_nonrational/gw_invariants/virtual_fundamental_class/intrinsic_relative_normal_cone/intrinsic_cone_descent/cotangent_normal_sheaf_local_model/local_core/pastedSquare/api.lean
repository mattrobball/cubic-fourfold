module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import Mathlib.CategoryTheory.Adjunction.Mates

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w
/-- Changing the chosen factorization of a composite changes its pasted
pullback comparison by the derived square isomorphism. -/
theorem pastedPullbackSquare
    {C C' Cm Cn : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory Cn]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {Jn : GrothendieckTopology Cn}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {Bn : Sheaf Jn CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    {p : RingedToposMorphism RA RB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    (σ : RingedToposMorphism.Iso p (p₁.comp p₂))
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄)) :
    (ringedToposPastedPullbackComp p₁ p₂ p σ).inv ≫
        (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv =
      (ringedToposPastedPullbackComp p₃ p₄ p (σ.trans sq)).inv := by
  have h0 := ringedToposTotalLeftPullback_coherence.2.1 p
  let := h0.choose
  let := h0.choose_spec
  have h1 := ringedToposTotalLeftPullback_coherence.2.1 p₁
  let := h1.choose
  let := h1.choose_spec
  have h2 := ringedToposTotalLeftPullback_coherence.2.1 p₂
  let := h2.choose
  let := h2.choose_spec
  have h3 := ringedToposTotalLeftPullback_coherence.2.1 p₃
  let := h3.choose
  let := h3.choose_spec
  have h4 := ringedToposTotalLeftPullback_coherence.2.1 p₄
  let := h4.choose
  let := h4.choose_spec
  have h5 := ringedToposTotalLeftPullback_coherence.2.1 (p₁.comp p₂)
  let := h5.choose
  let := h5.choose_spec
  have h6 := ringedToposTotalLeftPullback_coherence.2.1 (p₃.comp p₄)
  let := h6.choose
  let := h6.choose_spec
  have e : (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv =
      ((totalPullbackCompositionComparison p₁ p₂).inv ≫
        (totalPullbackTwoMorphismComparison sq).hom) ≫
        (totalPullbackCompositionComparison p₃ p₄).hom := by
    exact congrArg (fun z => z.inv) (ringedToposDerivedPullbackSquareIso_eq_factorization p₁ p₄ p₃ p₂ sq)
  rw [e, ringedToposPastedPullbackComp_inv, ringedToposPastedPullbackComp_inv,
    totalPullbackTwoMorphismComparison_trans σ sq, Iso.trans_hom]
  simp only [Category.assoc]
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  rfl
end HodgeAtoms.Stack.CotangentLocal
