module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_second_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.iso_diamond
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting

public noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Both paths from a chart to the base scheme give the same inverse-image
comparison when the chart map extends across a thickening over the base. -/
theorem traceKernel_cell_cube
    {S : Scheme.{u}} {U X Y X' W : StackInGroupoids.{u}}
    (hB : IsDeligneMumford (schemeStack S)) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hW : IsDeligneMumford W)
    (p : StackInGroupoids.Hom Y (schemeStack S)) (F : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom X X') (h : StackInGroupoids.Hom X' (schemeStack S))
    (V : StackInGroupoids.Hom U X) (V' : StackInGroupoids.Hom W X')
    (c : StackInGroupoids.Hom U W) (l : StackInGroupoids.Hom W Y)
    (E : @Iso (X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (F.vcomp p) (j.vcomp h))
    (γ : @Iso (U.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _
      (V.vcomp j) (c.vcomp V'))
    (τ : @Iso (U.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
      (V.vcomp F) (c.vcomp l))
    (θ : @Iso (W.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (l.vcomp p) (V'.vcomp h)) :
    ∀ A, (inducedEtaleRingedToposMorphism V hX hU).geometric.L.map
        ((etaleRingedToposSquareIso hY hB hX hX' p h F j E).toGeometricIso.alpha.hom.app A) ≫
      (etaleRingedToposSquareIso hX hX' hU hW j V' V c γ).toGeometricIso.alpha.hom.app
        ((inducedEtaleRingedToposMorphism h hB hX').geometric.L.obj A) =
      (etaleRingedToposSquareIso hX hY hU hW F l V c τ).toGeometricIso.alpha.hom.app
        ((inducedEtaleRingedToposMorphism p hB hY).geometric.L.obj A) ≫
      (inducedEtaleRingedToposMorphism c hW hU).geometric.L.map
        ((etaleRingedToposSquareIso hY hB hW hX' p h l V' θ).toGeometricIso.alpha.hom.app A) := by
  intro A
  have he : pasteSquareCells E γ =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ p ≪≫
      Pseudofunctor.StrongTrans.associator c l p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) c θ := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) b _ _
  have hd := congrArg (fun z => (etaleRingedToposTwoCellIso hB hU z).toGeometricIso.alpha) he
  simp only [pasteSquareCells, etaleRingedToposTwoCellIso_trans,
    Sheaf.RingedToposMorphism.Iso.trans_alpha, etaleRingedToposTwoCellIso_symm_alpha] at hd
  obtain ⟨_, _, b₁, d₁, e₁⟩ := etaleRingedToposComposition_pentagon hB hY hX hU p F V
  have h₁ := congrArg (fun e => e.toGeometricIso.alpha) e₁
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at h₁
  rw [b₁, d₁] at h₁
  obtain ⟨_, _, b₂, d₂, e₂⟩ := etaleRingedToposComposition_pentagon hB hX' hX hU h j V
  have h₂ := congrArg (fun e => e.toGeometricIso.alpha) e₂
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at h₂
  rw [b₂, d₂] at h₂
  obtain ⟨_, _, b₃, d₃, e₃⟩ := etaleRingedToposComposition_pentagon hB hX' hW hU h V' c
  have h₃ := congrArg (fun e => e.toGeometricIso.alpha) e₃
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at h₃
  rw [b₃, d₃] at h₃
  obtain ⟨_, _, b₄, d₄, e₄⟩ := etaleRingedToposComposition_pentagon hB hY hW hU p l c
  have h₄ := congrArg (fun e => e.toGeometricIso.alpha) e₄
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at h₄
  rw [b₄, d₄] at h₄
  have k₁ := etaleTwoCellWhiskerComp_alpha hB hX hX' hU h j V E
  have k₂ := etaleTwoCellWhiskerSecondComp_alpha hB hX' hU h γ
  have k₃ := etaleTwoCellWhiskerSecondComp_alpha hB hY hU p τ
  have k₄ := etaleTwoCellWhiskerComp_alpha hB hW hX' hU h V' c θ
  have z := traceKernel_iso_diamond _ _ _ _ _ _ h₁ _ _ _ _ _ _ h₂
    _ _ _ _ _ _ h₃ _ _ _ _ _ _ h₄ _ _ _ _ _ _ _ _ k₁ k₂ k₃ k₄ hd
  have ha {D G : StackInGroupoids.{u}} (a : IsDeligneMumford D)
      (b : IsDeligneMumford G) (x : StackInGroupoids.Hom D (schemeStack S))
      (y : StackInGroupoids.Hom G D) (v : StackInGroupoids.Hom U G) :
      ((inducedEtaleRingedToposMorphism x hB a).associator
        (inducedEtaleRingedToposMorphism y a b)
        (inducedEtaleRingedToposMorphism v b hU)).toGeometricIso.alpha =
      Functor.associator (inducedEtaleRingedToposMorphism x hB a).geometric.L
        (inducedEtaleRingedToposMorphism y a b).geometric.L
        (inducedEtaleRingedToposMorphism v b hU).geometric.L := rfl
  simp only [ha, etaleRingedToposSquareIso, Sheaf.RingedToposMorphism.Iso.trans_alpha,
    ringedToposIsoSymm_alpha, ← Functor.isoWhiskerRight_trans,
    ← Functor.isoWhiskerLeft_trans] at z ⊢
  simpa [Sheaf.RingedToposMorphism.comp, GeometricMorphism.comp] using congrArg (fun e => e.hom.app A) z

end HodgeAtoms.Stack
