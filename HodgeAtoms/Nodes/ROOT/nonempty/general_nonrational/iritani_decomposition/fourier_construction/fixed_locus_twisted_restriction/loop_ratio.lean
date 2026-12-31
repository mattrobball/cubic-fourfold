module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_loop
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Compare two lifts of a loop into one refinement. Using their
ratio avoids a choice of shift comparison for the identity isomorphism. -/
theorem bigJFixed_loop_ratio {X D : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack (schemeStack S)) (hD : IsAlgebraicStack D)
    (q : St X ⟶ St D) (γ : St D ⟶ St (schemeStack S)) (η : q ≅ q)
    {G J : RelativeDmCotangentPresentation (q ≫ γ)} {R F : RelativeDmCotangentPresentation q}
    (U : StackCotangentTransitivityForComposite q γ hX hD hS R G)
    (V : StackCotangentTransitivityForComposite q γ hX hD hS F J) :
    let H := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St X)) hX hX
    let i := dmDerivedPullbackIdentityIso X hX
    let e := (λ_ q) ≪≫ (ρ_ q).symm
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let D₀ := (RelativeDmCotangentDescent hX hX hD hD q q (𝟙 _) (𝟙 _) e R F).val
    let D₁ := (RelativeDmCotangentDescent hX hX hD hD q q (𝟙 _) (𝟙 _) t R F).val
    let v := i.inv.app (F.cotangentObject hX hD) ≫
      (RelativeDmCotangentDescent hX hX hD hD q q (𝟙 _) (𝟙 _) t F F).val
    let g := relativeDmCotangentChangeBaseMap γ _ V.chartComparison hX hD hS
    ∀ [H.CommShift ℤ] (z₀ z₁ : H.obj U.pullback ≅ V.pullback),
      H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ z₀.hom⟦(1 : ℤ)⟧' =
        D₀ ≫ V.transitivity →
      H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ z₁.hom⟦(1 : ℤ)⟧' =
        D₁ ≫ V.transitivity →
      z₀.hom ≫ V.first = z₁.hom ≫ V.first →
      let y := (z₀.symm ≪≫ z₁).hom
      𝟙 _ ≫ g = g ≫ v ∧ v ≫ V.transitivity = V.transitivity ≫ y⟦(1 : ℤ)⟧' ∧
        y⟦(1 : ℤ)⟧' ≫ V.middle = V.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' := by
  intro H i e t D₀ D₁ v g sh z₀ z₁ h₀ h₁ hf y
  have hD₀ : IsIso D₀ := by
    have u := relativeDmCotangentDescent_comp_identitySquareIso hX hX hD hD q q
      (𝟙 _) (𝟙 _) e R R F
    have hi := (relativeDmCotangent_pasting hX hX hX hD hD hD
      (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) e e R R R).1
    unfold D₀
    rw [← u, hi]
    infer_instance
  have he : e ≪≫ whiskerRightIso η (𝟙 (St D)) = t := by
    apply Iso.ext
    simp only [e,t,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
    bicategory
  have hd : D₀ ≫ v = D₁ := by
    unfold D₀ v D₁
    rw [bigJFixed_dl_loop, he]
  have hfirst : y ≫ V.first = V.first := by
    change (z₀.inv ≫ z₁.hom) ≫ V.first = _
    rw [Category.assoc,← hf,z₀.inv_hom_id_assoc]
  refine ⟨bigJFixed_loop_absolute hX hS hD q γ η J F V.chartComparison,?_,?_⟩
  · apply (cancel_epi D₀).mp
    rw [← Category.assoc,hd,← h₁,← Category.assoc D₀,← h₀]
    simp only [y, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Functor.map_comp,
      z₀.hom_inv_id_assoc]
  · rw [V.middle_eq,Preadditive.comp_neg,← Functor.map_comp,hfirst,
      CategoryTheory.Functor.map_id,Category.comp_id]

end HodgeAtoms.Stack
