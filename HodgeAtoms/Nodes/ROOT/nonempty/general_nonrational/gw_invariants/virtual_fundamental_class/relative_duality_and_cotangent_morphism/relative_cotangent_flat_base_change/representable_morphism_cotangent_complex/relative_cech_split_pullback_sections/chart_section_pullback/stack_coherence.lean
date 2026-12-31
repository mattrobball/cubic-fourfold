module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.dm_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {X Y Z : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)

set_option backward.isDefEq.respectTransparency false in
/-- Pasting section pairs commutes with a 2-cell in the first morphism. -/
theorem etaleCompositeSectionPair_whiskerLeft
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f₁ ≅ f₂)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f₂ V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op T)) :
    (⟨(etaleCompositeSectionPair f₂ g hX hY hZ V U T s t).1,
      (etaleCompositeSectionPair f₂ g hX hY hZ V U T s t).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α).symm⟩ :
      (sectionPairPresheaf (g.vcomp f₁) V hX hZ).obj (op T)) =
    etaleCompositeSectionPair f₁ g hX hY hZ V U T
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v α.symm⟩ t := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext; intro Q
  apply Cat.Hom₂.ext; ext x; rcases x with ⟨⟨x⟩⟩
  change ((etaleCompositeSectionPair f₂ g hX hY hZ V U T s t).2.hom.as.app Q).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      (α.inv.as.app Q).toNatTrans.app
        ((g.app Q).toFunctor.obj ((T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) =
    ((etaleCompositeSectionPair f₁ g hX hY hZ V U T
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v α.symm⟩
        t).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  rw [etaleCompositeSectionPair_snd_app, etaleCompositeSectionPair_snd_app]
  change ((s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (t.1.hom.app Q.as x))) ≫
        (f₂.app Q).toFunctor.map ((t.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
      (α.inv.as.app Q).toNatTrans.app
        ((g.app Q).toFunctor.obj ((T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) =
    ((s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (t.1.hom.app Q.as x))) ≫
        (α.inv.as.app Q).toNatTrans.app
          ((U.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (t.1.hom.app Q.as x))))) ≫
      (f₁.app Q).toFunctor.map ((t.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
  rw [Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((α.inv.as.app Q).toNatTrans.naturality
    ((t.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))))

set_option backward.isDefEq.respectTransparency false in
/-- Pasting section pairs commutes with a 2-cell in the second morphism. -/
theorem etaleCompositeSectionPair_whiskerRight
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {g₁ g₂ : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (β : g₁ ≅ g₂)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g₂ U hY hZ).obj (op T)) :
    (⟨(etaleCompositeSectionPair f g₂ hX hY hZ V U T s t).1,
      (etaleCompositeSectionPair f g₂ hX hY hZ V U T s t).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f).symm⟩ :
      (sectionPairPresheaf (g₁.vcomp f) V hX hZ).obj (op T)) =
    etaleCompositeSectionPair f g₁ hX hY hZ V U T s
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v β.symm⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext; intro Q
  apply Cat.Hom₂.ext; ext x; rcases x with ⟨⟨x⟩⟩
  change ((etaleCompositeSectionPair f g₂ hX hY hZ V U T s t).2.hom.as.app Q).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      (f.app Q).toFunctor.map
        ((β.inv.as.app Q).toNatTrans.app ((T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) =
    ((etaleCompositeSectionPair f g₁ hX hY hZ V U T s
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v β.symm⟩
        ).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  rw [etaleCompositeSectionPair_snd_app, etaleCompositeSectionPair_snd_app]
  change ((s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (t.1.hom.app Q.as x))) ≫
        (f.app Q).toFunctor.map ((t.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) ≫
      (f.app Q).toFunctor.map
        ((β.inv.as.app Q).toNatTrans.app ((T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)))) =
    (s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (t.1.hom.app Q.as x))) ≫
      (f.app Q).toFunctor.map
        ((t.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (β.inv.as.app Q).toNatTrans.app ((T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x))))
  rw [Category.assoc, ← Functor.map_comp]

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- Module pullback along the étale morphism of a stack map. -/
noncomputable abbrev etalePullback (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) :=
  HodgeAtoms.dmModulePullback f hX hY

/-- The comparison of module pullbacks for a composite of ringed-topos 2-isos is the
composite of the comparisons. -/
theorem mpTwoIso_trans {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g h : Sheaf.RingedToposMorphism R S}
    (a : Sheaf.RingedToposMorphism.Iso f g) (b : Sheaf.RingedToposMorphism.Iso g h) :
    Sheaf.modulePullbackTwoIso.{u + 1} (a.trans b) =
      Sheaf.modulePullbackTwoIso.{u + 1} a ≪≫ Sheaf.modulePullbackTwoIso.{u + 1} b :=
  Sheaf.modulePullback_coherence.2.1 a b

/-- The comparison of module pullbacks along isomorphic stack morphisms. -/
noncomputable def etalePullbackTwoIso
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f₁ ≅ f₂) :
    etalePullback hX hY f₁ ≅ etalePullback hX hY f₂ :=
  Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hY α)

theorem etalePullbackTwoIso_trans
    {f₁ f₂ f₃ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f₁ ≅ f₂) (β : f₂ ≅ f₃) :
    etalePullbackTwoIso hX hY (α ≪≫ β) =
      etalePullbackTwoIso hX hY α ≪≫ etalePullbackTwoIso hX hY β := by
  unfold etalePullbackTwoIso
  rw [etaleRingedToposTwoCellIso_trans]
  exact mpTwoIso_trans _ _

/-- The composite comparison is natural in the first morphism. -/
theorem etalePullbackCompIso_whiskerLeft
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f₁ ≅ f₂)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :
    etalePullbackTwoIso hX hZ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α) ≪≫
        HodgeAtoms.etaleModuleCompIso f₂ g hX hY hZ =
      HodgeAtoms.etaleModuleCompIso f₁ g hX hY hZ ≪≫
        Functor.isoWhiskerRight (etalePullbackTwoIso hX hY α)
          (etalePullback hY hZ g) := by
  let F₁ := inducedEtaleRingedToposMorphism f₁ hX hY
  let F₂ := inducedEtaleRingedToposMorphism f₂ hX hY
  let G := inducedEtaleRingedToposMorphism g hY hZ
  obtain ⟨e₁, he₁, hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F₁ F₂ G G).1
    (etaleRingedToposTwoCellIso hX hY α)
  have he₁_beta : e₁.toGeometricIso.beta = Functor.isoWhiskerLeft G.geometric.R
      (etaleRingedToposTwoCellIso hX hY α).toGeometricIso.beta := by
    have hsymm : e₁.toGeometricIso.beta.symm = (Functor.isoWhiskerLeft G.geometric.R
        (etaleRingedToposTwoCellIso hX hY α).toGeometricIso.beta).symm := by
      apply Iso.ext
      rw [Sheaf.geometricIso_beta_eq_conjugate e₁.toGeometricIso,
        Sheaf.geometricIso_beta_eq_conjugate (etaleRingedToposTwoCellIso hX hY α).toGeometricIso]
      change conjugateEquiv (F₂.geometric.adj.comp G.geometric.adj)
          (F₁.geometric.adj.comp G.geometric.adj) e₁.toGeometricIso.alpha.hom =
        Functor.whiskerLeft G.geometric.R
          (conjugateEquiv F₂.geometric.adj F₁.geometric.adj
            (etaleRingedToposTwoCellIso hX hY α).toGeometricIso.alpha.hom)
      rw [he₁]
      exact conjugateEquiv_whiskerRight F₂.geometric.adj F₁.geometric.adj G.geometric.adj _
    exact Iso.ext (congrArg Iso.inv hsymm)
  have hring :
      (etaleRingedToposTwoCellIso hX hZ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).trans
        (etaleRingedToposCompositionIso f₂ g hX hY hZ) =
      (etaleRingedToposCompositionIso f₁ g hX hY hZ).trans e₁ := by
    apply ringedIso_eq_of_beta_hom
    intro Q
    rw [ringedIso_trans_beta, ringedIso_trans_beta]
    simp only [Iso.trans_hom, NatTrans.comp_app, he₁_beta]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    apply ObjectProperty.hom_ext; ext T t; cases T with | op T =>
    let ψ' : (sectionPairFunctor (g.vcomp f₂) hX hZ).obj V ⟶ Q :=
      ((etaleRingedToposTwoCellIso hX hZ
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    let ψ'' : (sectionPairFunctor f₁ hX hY).obj V ⟶ G.geometric.R.obj Q :=
      ((etaleRingedToposCompositionIso
        f₁ g hX hY hZ).toGeometricIso.beta.hom.app Q).hom.app (op V) ψ
    have hL1 := etaleCompIso_beta_hom_eval f₂ g hX hY hZ Q V ψ' U s T t
    have hL2 := etaleTwoCell_beta_hom_eval hX hZ
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α) Q V ψ T
      (etaleCompositeSectionPair f₂ g hX hY hZ V U T s t)
    have hR1 := etaleTwoCell_beta_hom_eval hX hY α (G.geometric.R.obj Q) V ψ'' U s
    have hR2 := etaleCompIso_beta_hom_eval f₁ g hX hY hZ Q V ψ U
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.v α.symm⟩ T t
    refine (hL1.trans hL2).trans (Eq.trans ?_
      ((congrArg (fun η => η.hom.app (op T) t) hR1).trans hR2).symm)
    exact congrArg (ψ.hom.app (op T))
      (etaleCompositeSectionPair_whiskerLeft hX hY hZ α g V U T s t)
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) hring
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  simp only [HodgeAtoms.etaleModuleCompIso_eq]
  unfold etalePullbackTwoIso
  rw [← Iso.trans_assoc, hT, Iso.trans_assoc, hsq₁, Iso.trans_assoc]

/-- The composite comparison is natural in the second morphism. -/
theorem etalePullbackCompIso_whiskerRight
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {g₁ g₂ : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (β : g₁ ≅ g₂) :
    etalePullbackTwoIso hX hZ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f) ≪≫
        HodgeAtoms.etaleModuleCompIso f g₂ hX hY hZ =
      HodgeAtoms.etaleModuleCompIso f g₁ hX hY hZ ≪≫
        Functor.isoWhiskerLeft
          (etalePullback hX hY f)
          (etalePullbackTwoIso hY hZ β) := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G₁ := inducedEtaleRingedToposMorphism g₁ hY hZ
  let G₂ := inducedEtaleRingedToposMorphism g₂ hY hZ
  obtain ⟨e₂, he₂, hsq₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F F G₁ G₂).2
    (etaleRingedToposTwoCellIso hY hZ β)
  have he₂_beta : e₂.toGeometricIso.beta = Functor.isoWhiskerRight
      (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.beta F.geometric.R := by
    have hsymm : e₂.toGeometricIso.beta.symm = (Functor.isoWhiskerRight
        (etaleRingedToposTwoCellIso hY hZ β).toGeometricIso.beta F.geometric.R).symm := by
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
    simp only [Iso.trans_hom, NatTrans.comp_app, he₂_beta]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    apply ObjectProperty.hom_ext; ext T t; cases T with | op T =>
    let ψ' : (sectionPairFunctor (g₂.vcomp f) hX hZ).obj V ⟶ Q :=
      ((etaleRingedToposTwoCellIso hX hZ
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    let ψ'' : (sectionPairFunctor f hX hY).obj V ⟶ G₁.geometric.R.obj Q :=
      ((etaleRingedToposCompositionIso
        f g₁ hX hY hZ).toGeometricIso.beta.hom.app Q).hom.app (op V) ψ
    have hL1 := etaleCompIso_beta_hom_eval f g₂ hX hY hZ Q V ψ' U s T t
    have hL2 := etaleTwoCell_beta_hom_eval hX hZ
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f) Q V ψ T
      (etaleCompositeSectionPair f g₂ hX hY hZ V U T s t)
    have hR1 := etaleTwoCell_beta_hom_eval hY hZ β Q U (ψ''.hom.app (op U) s) T t
    have hR2 := etaleCompIso_beta_hom_eval f g₁ hX hY hZ Q V ψ U s T
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso T.v β.symm⟩
    refine (hL1.trans hL2).trans (Eq.trans ?_ (hR1.trans hR2).symm)
    exact congrArg (ψ.hom.app (op T))
      (etaleCompositeSectionPair_whiskerRight hX hY hZ f β V U T s t)
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) hring
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  simp only [HodgeAtoms.etaleModuleCompIso_eq]
  unfold etalePullbackTwoIso
  rw [← Iso.trans_assoc, hT, Iso.trans_assoc, hsq₂, Iso.trans_assoc]

private theorem coherence_chain {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₃ ⟶ x₄}
    {e : x₀ ⟶ x₅} {f : x₅ ⟶ x₄} {g : x₄ ⟶ x₆} {h : x₆ ⟶ x₇} {i : x₃ ⟶ x₈} {j : x₈ ⟶ x₇}
    {y₁ y₂ : C} {k : x₂ ⟶ y₁} {l : y₁ ⟶ x₈} {m : x₅ ⟶ y₂} {n : y₂ ⟶ x₆}
    (hP : a ≫ b ≫ c ≫ d = e ≫ f) (hA : d ≫ g ≫ h = i ≫ j)
    (hS1 : c ≫ i = k ≫ l) (hS2 : f ≫ g = m ≫ n) :
    (e ≫ m) ≫ n ≫ h = a ≫ (b ≫ k) ≫ l ≫ j := by
  simp only [Category.assoc]
  rw [← reassoc_of% hS2, ← reassoc_of% hP, hA, reassoc_of% hS1]

/-- A pentagon of ringed-topos morphisms gives the pentagon of module pullbacks. -/
private theorem modulePullbackCompIso_pentagon
    {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    {T : Sheaf.RingedToposMorphism R₁ R₂} {R : Sheaf.RingedToposMorphism R₂ R₃}
    {Q : Sheaf.RingedToposMorphism R₃ R₄} {Trt : Sheaf.RingedToposMorphism R₁ R₃}
    {Rqr : Sheaf.RingedToposMorphism R₂ R₄} {H H' : Sheaf.RingedToposMorphism R₁ R₄}
    (θ : Sheaf.RingedToposMorphism.Iso H H')
    (a : Sheaf.RingedToposMorphism.Iso H' (Trt.comp Q))
    (b : Sheaf.RingedToposMorphism.Iso H (T.comp Rqr))
    (c : Sheaf.RingedToposMorphism.Iso Trt (T.comp R))
    (d : Sheaf.RingedToposMorphism.Iso Rqr (R.comp Q))
    (e₁ : Sheaf.RingedToposMorphism.Iso (Trt.comp Q) ((T.comp R).comp Q))
    (e₂ : Sheaf.RingedToposMorphism.Iso (T.comp Rqr) (T.comp (R.comp Q)))
    (he₁ : e₁.toGeometricIso.alpha =
      Functor.isoWhiskerRight c.toGeometricIso.alpha Q.geometric.L)
    (he₂ : e₂.toGeometricIso.alpha =
      Functor.isoWhiskerLeft T.geometric.L d.toGeometricIso.alpha)
    (hpent : θ.trans (a.trans (e₁.trans (Sheaf.RingedToposMorphism.associator T R Q))) =
      b.trans e₂)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    ((Sheaf.modulePullbackTwoIso.{u + 1} b).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} T Rqr).hom.app M) ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} d).hom.app ((Sheaf.modulePullback.{u + 1} _ _ T).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} R Q).hom.app
          ((Sheaf.modulePullback.{u + 1} _ _ T).obj M) =
      (Sheaf.modulePullbackTwoIso.{u + 1} θ).hom.app M ≫
        ((Sheaf.modulePullbackTwoIso.{u + 1} a).hom.app M ≫
          (Sheaf.modulePullbackCompIso.{u + 1} Trt Q).hom.app M) ≫
        (Sheaf.modulePullback.{u + 1} _ _ Q).map
          ((Sheaf.modulePullbackTwoIso.{u + 1} c).hom.app M ≫
            (Sheaf.modulePullbackCompIso.{u + 1} T R).hom.app M) := by
  obtain ⟨e₁', he₁', hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 Trt (T.comp R) Q Q).1 c
  obtain ⟨e₂', he₂', hsq₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 T T Rqr (R.comp Q)).2 d
  have h1eq : e₁ = e₁' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₁ e₁' (he₁.trans he₁'.symm)
  have h2eq : e₂ = e₂' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₂ e₂' (he₂.trans he₂'.symm)
  subst h1eq; subst h2eq
  have hA := congrArg (fun i => i.hom.app M) (Sheaf.modulePullback_coherence.2.2.1 T R Q)
  have hP := congrArg (fun e => (Sheaf.modulePullbackTwoIso.{u + 1} e).hom.app M) hpent
  have hS1 := congrArg (fun i => i.hom.app M) hsq₁
  have hS2 := congrArg (fun i => i.hom.app M) hsq₂
  rw [mpTwoIso_trans, mpTwoIso_trans, mpTwoIso_trans, mpTwoIso_trans] at hP
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at hA hP hS1 hS2
  rw [Functor.map_comp]
  exact coherence_chain hP hA hS1 hS2

/-- The two ways of comparing the pullback along a triple composite agree. -/
theorem etalePullbackCompIso_assoc {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (HodgeAtoms.etaleModuleCompIso t (q.vcomp r) hX hY hW).hom.app M ≫
        (HodgeAtoms.etaleModuleCompIso r q hY hZ hW).hom.app
          ((etalePullback hX hY t).obj M) =
      (etalePullbackTwoIso hX hW (Pseudofunctor.StrongTrans.associator q r t)).hom.app M ≫
        (HodgeAtoms.etaleModuleCompIso (r.vcomp t) q hX hZ hW).hom.app M ≫
          (etalePullback hZ hW q).map
            ((HodgeAtoms.etaleModuleCompIso t r hX hY hZ).hom.app M) := by
  obtain ⟨e₁, e₂, he₁, he₂, hpent⟩ := etaleRingedToposComposition_pentagon hX hY hZ hW t r q
  simp only [HodgeAtoms.etaleModuleCompIso_eq, Iso.trans_hom, NatTrans.comp_app,
    etalePullbackTwoIso]
  exact modulePullbackCompIso_pentagon _ _ _ _ _ e₁ e₂ he₁ he₂ hpent M

/-- For a 2-cell `l : g ≅ m ≫ w`, pullback along `g` is pullback along `w` followed by
pullback along `m`. -/
noncomputable def etalePullbackCell
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w) :
    etalePullback hX hZ g ≅ etalePullback hX hY w ⋙ etalePullback hY hZ m :=
  etalePullbackTwoIso hX hZ l ≪≫ HodgeAtoms.etaleModuleCompIso w m hX hY hZ

theorem etalePullbackCell_eq
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w) :
    etalePullbackCell hX hY hZ w m l =
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hZ l) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso w m hX hY hZ) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism w hX hY)
          (inducedEtaleRingedToposMorphism m hY hZ) := by
  rw [etalePullbackCell, etalePullbackTwoIso, HodgeAtoms.etaleModuleCompIso_eq]

theorem etalePullbackCell_hom_app
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackCell hX hY hZ w m l).hom.app M =
      (etalePullbackTwoIso hX hZ l).hom.app M ≫
        (HodgeAtoms.etaleModuleCompIso w m hX hY hZ).hom.app M := by
  rw [etalePullbackCell, Iso.trans_hom, NatTrans.comp_app]

/-- Changing `g` along a 2-cell composes the cells. -/
theorem etalePullbackCell_trans
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g g' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (k : g' ≅ g)
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackCell hX hY hZ w m (k ≪≫ l)).hom.app M =
      (etalePullbackTwoIso hX hZ k).hom.app M ≫ (etalePullbackCell hX hY hZ w m l).hom.app M := by
  rw [etalePullbackCell_hom_app, etalePullbackCell_hom_app, etalePullbackTwoIso_trans,
    Iso.trans_hom, NatTrans.comp_app, Category.assoc]

private theorem paste_chain {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : C} {l' : x₀ ⟶ x₁} {c₁ : x₁ ⟶ x₂} {tμ : x₂ ⟶ x₃}
    {c₂ : x₃ ⟶ x₄} {tw : x₁ ⟶ x₅} {c₃ : x₅ ⟶ x₃} {ta : x₅ ⟶ x₆} {c₄ : x₆ ⟶ x₇} {pc : x₇ ⟶ x₄}
    {θ : x₀ ⟶ x₈} {tl : x₈ ⟶ x₆} {c₅ : x₈ ⟶ x₉} {pl : x₉ ⟶ x₇}
    (h1 : tw ≫ c₃ = c₁ ≫ tμ) (h2 : tl ≫ c₄ = c₅ ≫ pl) (h3 : c₃ ≫ c₂ = ta ≫ c₄ ≫ pc)
    (h4 : l' ≫ tw ≫ ta = θ ≫ tl) :
    l' ≫ c₁ ≫ tμ ≫ c₂ = θ ≫ c₅ ≫ pl ≫ pc := by
  rw [← reassoc_of% h1, h3, ← reassoc_of% h2, ← reassoc_of% h4]

/-- The comparisons for two composable factorizations paste. -/
theorem etalePullbackCell_paste {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (t : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {m' : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (μ : m' ≅ Pseudofunctor.StrongTrans.vcomp t m)
    {g' : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (θ : g' ≅ Pseudofunctor.StrongTrans.vcomp t g)
    (l' : g' ≅ Pseudofunctor.StrongTrans.vcomp m' w)
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ w ≪≫
        Pseudofunctor.StrongTrans.associator t m w =
      θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t l)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackCell hX hY hW w m' l').hom.app M ≫
        (etalePullbackCell hY hZ hW m t μ).hom.app ((etalePullback hX hY w).obj M) =
      (etalePullbackCell hX hZ hW g t θ).hom.app M ≫
        (etalePullback hZ hW t).map ((etalePullbackCell hX hY hZ w m l).hom.app M) := by
  have h1 := congrArg (fun i => i.hom.app M)
    (etalePullbackCompIso_whiskerRight hX hY hW w μ)
  have h2 := congrArg (fun i => i.hom.app M)
    (etalePullbackCompIso_whiskerLeft hX hZ hW l t)
  have h3 := etalePullbackCompIso_assoc hX hY hZ hW w m t M
  have h4 := congrArg (fun k => (etalePullbackTwoIso hX hW k).hom.app M) h
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    etalePullbackTwoIso_trans] at h1 h2 h4
  rw [etalePullbackCell_hom_app, etalePullbackCell_hom_app, etalePullbackCell_hom_app,
    etalePullbackCell_hom_app, Functor.map_comp, Category.assoc, Category.assoc]
  exact paste_chain h1 h2 h3 h4

/-- Evaluation of the comparison on a pulled-back section. -/
theorem etalePullbackCell_eval
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf w V hX hY).obj (op U))
    (t : (sectionPairPresheaf m U hY hZ).obj (op T)) (x : ↥(M.val.obj (op V))) :
    ((etalePullbackCell hX hY hZ w m l).hom.app M).val.app (op T)
        (etaleSectionPullbackPub g hX hZ M V T
          ⟨(etaleCompositeSectionPair w m hX hY hZ V U T s t).1,
            (etaleCompositeSectionPair w m hX hY hZ V U T s t).2 ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩ x) =
      etaleSectionPullbackPub m hY hZ ((etalePullback hX hY w).obj M) U T t
        (etaleSectionPullbackPub w hX hY M V U s x) := by
  rw [etalePullbackCell_hom_app, Stacks.Root.SheafOfModules.comp_val_app_apply]
  have h1 := etaleSectionPullbackPub_twoIso_pub hX hZ l M V T
    (etaleCompositeSectionPair w m hX hY hZ V U T s t) x
  have h2 := etaleSectionPullbackPub_comp_pub w m hX hY hZ M V U T s t x
  refine (congrArg _ h1).trans ?_
  rw [HodgeAtoms.etaleModuleCompIso_hom_app,
    Stacks.Root.SheafOfModules.comp_val_app_apply]
  exact h2

end HodgeAtoms.Stack
