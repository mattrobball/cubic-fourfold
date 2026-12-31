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

/-!
# Pasting two 2-commutative squares of Deligne-Mumford stacks

The comparison of the small étale topoi around the outer square of two adjacent squares is the
pasting of the comparisons around the two squares.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The 2-cell of the outer square of two adjacent 2-commutative squares. -/
abbrev pasteSquareCells {F X F' X' F'' X'' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {f' : StackInGroupoids.Hom X'' X'} {g' : StackInGroupoids.Hom F'' F'}
    {i'' : StackInGroupoids.Hom F'' X''}
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f')) :
    @Iso (F''.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      ((g'.vcomp g).vcomp i) (i''.vcomp (f'.vcomp f)) :=
  Pseudofunctor.StrongTrans.associator g' g i ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' c ≪≫
    (Pseudofunctor.StrongTrans.associator g' i' f).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' f ≪≫
    Pseudofunctor.StrongTrans.associator i'' f' f

/-- The comparison around an outer square, from three associativity relations and two whiskering
relations. -/
private theorem paste_isos {T : Type*} [Category* T]
    {A₁ A₂ A₃ A₄ A₅ A₆ U V V' N₁ N₂ Z Z' M₁ M₂ Y Y' O : T}
    (t₁ : A₁ ≅ A₂) (w₁ : A₂ ≅ A₃) (t₂ : A₄ ≅ A₃) (w₂ : A₄ ≅ A₅) (t₃ : A₅ ≅ A₆)
    (K₁ : A₁ ≅ U) (K₆ : A₆ ≅ O) (n₁ : A₂ ≅ N₁) (n₂ : A₃ ≅ N₂) (m₁ : A₄ ≅ M₁) (m₂ : A₅ ≅ M₂)
    (r₁ : N₁ ≅ V') (a₁ : V' ≅ V) (s₁ : U ≅ V) (u₁ : N₁ ≅ N₂) (r₂ : N₂ ≅ Z') (a₂ : Z' ≅ Z)
    (s₂ : M₁ ≅ Z) (u₂ : M₁ ≅ M₂) (r₃ : O ≅ Y') (a₃ : Y' ≅ Y) (s₃ : M₂ ≅ Y)
    (h₁ : t₁ ≪≫ n₁ ≪≫ r₁ ≪≫ a₁ = K₁ ≪≫ s₁) (h₂ : n₁ ≪≫ u₁ = w₁ ≪≫ n₂)
    (h₃ : t₂ ≪≫ n₂ ≪≫ r₂ ≪≫ a₂ = m₁ ≪≫ s₂) (h₄ : w₂ ≪≫ m₂ = m₁ ≪≫ u₂)
    (h₅ : t₃ ≪≫ K₆ ≪≫ r₃ ≪≫ a₃ = m₂ ≪≫ s₃) :
    K₁.symm ≪≫ (t₁ ≪≫ w₁ ≪≫ t₂.symm ≪≫ w₂ ≪≫ t₃) ≪≫ K₆ =
      s₁ ≪≫ a₁.symm ≪≫ (r₁.symm ≪≫ u₁ ≪≫ r₂) ≪≫ a₂ ≪≫ (s₂.symm ≪≫ u₂ ≪≫ s₃) ≪≫
        a₃.symm ≪≫ r₃.symm := by
  have e₁ : t₁ = K₁ ≪≫ s₁ ≪≫ a₁.symm ≪≫ r₁.symm ≪≫ n₁.symm := by
    rw [← Iso.trans_assoc K₁, ← h₁]; ext; simp
  have e₂ : w₁ = n₁ ≪≫ u₁ ≪≫ n₂.symm := by
    rw [← Iso.trans_assoc n₁, h₂]; ext; simp
  have e₃ : t₂ = m₁ ≪≫ s₂ ≪≫ a₂.symm ≪≫ r₂.symm ≪≫ n₂.symm := by
    rw [← Iso.trans_assoc m₁, ← h₃]; ext; simp
  have e₄ : w₂ = m₁ ≪≫ u₂ ≪≫ m₂.symm := by
    rw [← Iso.trans_assoc m₁, ← h₄]; ext; simp
  have e₅ : t₃ = m₂ ≪≫ s₃ ≪≫ a₃.symm ≪≫ r₃.symm ≪≫ K₆.symm := by
    rw [← Iso.trans_assoc m₂, ← h₅]; ext; simp
  rw [e₁, e₂, e₃, e₄, e₅]
  ext
  simp

/-- The associativity relation for the comparisons of composites, on inverse images. -/
private theorem etaleComposition_pentagon_alpha {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (h : StackInGroupoids.Hom W Z) :
    (etaleRingedToposTwoCellIso hX hW
        (Pseudofunctor.StrongTrans.associator h g f)).toGeometricIso.alpha ≪≫
      (etaleRingedToposCompositionIso (g.vcomp f) h hX hZ hW).toGeometricIso.alpha ≪≫
      Functor.isoWhiskerRight (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.alpha
        (inducedEtaleRingedToposMorphism h hZ hW).geometric.L ≪≫
      Functor.associator (inducedEtaleRingedToposMorphism f hX hY).geometric.L
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.L
        (inducedEtaleRingedToposMorphism h hZ hW).geometric.L =
      (etaleRingedToposCompositionIso f (h.vcomp g) hX hY hW).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism f hX hY).geometric.L
          (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.alpha := by
  obtain ⟨e₁, e₂, h₁, h₂, hp⟩ := etaleRingedToposComposition_pentagon hX hY hZ hW f g h
  have hα := congrArg (fun e => e.toGeometricIso.alpha) hp
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at hα
  rw [h₁, h₂] at hα
  exact hα

/-- The comparison of the small étale topoi around the outer square of two adjacent squares is the
pasting of the comparisons around the two squares. -/
theorem etaleRingedToposSquareIso_paste {F X F' X' F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g.vcomp i) (i'.vcomp f))
    (c' : @Iso (F''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _ (g'.vcomp i') (i''.vcomp f')) :
    RingedToposChartCellPastes
      (etaleRingedToposSquareIso hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i''
        (pasteSquareCells c c'))
      (etaleRingedToposSquareIso hF hX hF' hX' i f g i' c)
      (etaleRingedToposSquareIso hF' hX' hF'' hX'' i' f' g' i'' c')
      (etaleRingedToposCompositionIso g g' hF hF' hF'')
      (etaleRingedToposCompositionIso f f' hX hX' hX'') := by
  rw [ringedToposChartCellPastes_iff]
  have h₁ := etaleComposition_pentagon_alpha hX hF hF' hF'' i g g'
  have h₂ := etaleTwoCellWhiskerComp_alpha hX hF' hX' hF'' f i' g' c
  have h₃ := etaleComposition_pentagon_alpha hX hX' hF' hF'' f i' g'
  have h₄ := etaleTwoCellWhiskerSecondComp_alpha hX hX' hF'' f c'
  have h₅ := etaleComposition_pentagon_alpha hX hX' hX'' hF'' f f' i''
  have h := paste_isos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅
  simp only [etaleRingedToposSquareIso, pasteSquareCells, etaleRingedToposTwoCellIso_trans,
    Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
    etaleRingedToposTwoCellIso_symm_alpha, Functor.isoWhiskerRight_trans,
    Functor.isoWhiskerLeft_trans, Functor.isoWhiskerRight_symm, Functor.isoWhiskerLeft_symm]
  exact h

end HodgeAtoms
