module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison is natural in the inner morphism: the two-cell comparison of
`β` whiskered by `f`, followed by the composition comparison for `f` and `g₂`, is the
composition comparison for `f` and `g₁` followed by the left whiskering of the two-cell
comparison of `β`, on inverse images. -/
@[blueprint "etale_two_cell_whisker_second_comp_alpha"]
theorem etaleTwoCellWhiskerSecondComp_alpha {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) {g₁ g₂ : StackInGroupoids.Hom Z Y}
    (β : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) g₁ g₂) :
    (etaleRingedToposTwoCellIso hX hZ
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso f g₂ hX hY hZ).toGeometricIso.alpha =
      (etaleRingedToposCompositionIso f g₁ hX hY hZ).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism f hX hY).geometric.L
          (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.alpha := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G₁ := inducedEtaleRingedToposMorphism g₁ hY hZ
  let G₂ := inducedEtaleRingedToposMorphism g₂ hY hZ
  let e₂ := ringedToposCompWhiskerSecondIso F (etaleRingedToposTwoCellIso hY hZ β)
  have he₂ : e₂.toGeometricIso.alpha = Functor.isoWhiskerLeft F.geometric.L
      (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.alpha :=
    ringedToposCompWhiskerSecondIso_alpha F (etaleRingedToposTwoCellIso hY hZ β)
  have he₂_beta : e₂.toGeometricIso.beta =
      Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.beta
        F.geometric.R := by
    have hsymm : e₂.toGeometricIso.beta.symm =
        (Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.beta
          F.geometric.R).symm := by
      apply Iso.ext
      rw [Sheaf.geometricIso_beta_eq_conjugate e₂.toGeometricIso,
        Sheaf.geometricIso_beta_eq_conjugate (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso]
      change conjugateEquiv (F.geometric.adj.comp G₂.geometric.adj)
          (F.geometric.adj.comp G₁.geometric.adj) e₂.toGeometricIso.alpha.hom =
        Functor.whiskerRight
          (conjugateEquiv G₂.geometric.adj G₁.geometric.adj
            (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.alpha.hom) F.geometric.R
      rw [he₂]
      exact conjugateEquiv_whiskerLeft G₂.geometric.adj G₁.geometric.adj F.geometric.adj _
    exact Iso.ext (congrArg Iso.inv hsymm)
  have hring :
      (etaleRingedToposTwoCellIso hX hZ
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).trans
        (etaleRingedToposCompositionIso f g₂ hX hY hZ) =
      (etaleRingedToposCompositionIso f g₁ hX hY hZ).trans e₂ := by
    apply ringedIso_eq_of_beta_hom
    intro Q
    rw [ringedIso_trans_beta, ringedIso_trans_beta]
    simp only [Iso.trans_hom, NatTrans.comp_app, he₂_beta, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    apply ObjectProperty.hom_ext; ext T t; cases T with | op T =>
    let ψ' : (sectionPairFunctor (g₂.vcomp f) hX hZ).obj V ⟶ Q :=
      ((etaleRingedToposTwoCellIso hX hZ
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    let ψ'' : (sectionPairFunctor f hX hY).obj V ⟶ G₁.geometric.R.obj Q :=
      ((etaleRingedToposCompositionIso f g₁ hX hY hZ).toGeometricIso.beta.hom.app Q).hom.app
        (op V) ψ
    have hL1 := etaleCompIso_beta_hom_eval f g₂ hX hY hZ Q V ψ' U s T t
    have hL2 := etaleTwoCell_beta_hom_eval hX hZ
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f) Q V ψ T
      (etaleCompositeSectionPair f g₂ hX hY hZ V U T s t)
    have hR1 := etaleTwoCell_beta_hom_eval hY hZ β Q U (ψ''.hom.app (op U) s) T t
    have hR2 := etaleCompIso_beta_hom_eval f g₁ hX hY hZ Q V ψ U s T
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v β.symm⟩
    refine (hL1.trans hL2).trans (Eq.trans ?_ (hR1.trans hR2).symm)
    apply congrArg (ψ.hom.app (op T))
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext; intro P
    apply Cat.Hom₂.ext; ext x; rcases x with ⟨⟨x⟩⟩
    change ((etaleCompositeSectionPair f g₂ hX hY hZ V U T s t).2.hom.as.app P).toNatTrans.app
          (ULift.up (Discrete.mk x)) ≫
        (f.app P).toFunctor.map
          ((β.inv.as.app P).toNatTrans.app ((T.v.app P).toFunctor.obj (ULift.up (Discrete.mk x)))) =
      ((etaleCompositeSectionPair f g₁ hX hY hZ V U T s
          ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v
            β.symm⟩).2.hom.as.app P).toNatTrans.app (ULift.up (Discrete.mk x))
    rw [etaleCompositeSectionPair_snd_app, etaleCompositeSectionPair_snd_app]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((f.app P).toFunctor.map_comp _ _).symm)
  have h := congrArg (fun e => e.toGeometricIso.alpha) hring
  exact h.trans (congrArg (_ ≪≫ ·) he₂)

end HodgeAtoms.Stack
