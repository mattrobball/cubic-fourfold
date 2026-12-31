module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.dm_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

private theorem etaleRingedToposTwoCellIso_refl
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    etaleRingedToposTwoCellIso hX hY (Iso.refl f) =
      Sheaf.RingedToposMorphism.Iso.refl (inducedEtaleRingedToposMorphism f hX hY) := by
  apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
  exact etaleRingedToposTwoCellIso_eqToIso_alpha hX hY rfl

private theorem spCongr_eq_twoIso {A B : Spaces.AlgSpace.{u}} {q r : A ⟶ B} (h : q = r) :
    spCongr h = Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A)
        (eqToIso (congrArg (fun k : A ⟶ B =>
          (Pseudofunctor.ofPresheafMap k.hom :
            (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)) h))) := by
  subst h
  rw [spCongr_eq]
  have hr := etaleRingedToposTwoCellIso_refl (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A)
    (Pseudofunctor.ofPresheafMap q.hom :
      (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
  have hm := (Sheaf.modulePullback_coherence.1 (spRinged q)).symm
  exact hm.trans (congrArg (Sheaf.modulePullbackTwoIso.{u + 1}) hr.symm)

private theorem ringedIso_beta_whiskerRight
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    {F₁ F₂ : Sheaf.RingedToposMorphism R₁ R₂} (a : Sheaf.RingedToposMorphism.Iso F₁ F₂)
    (G : Sheaf.RingedToposMorphism R₂ R₃)
    (e : Sheaf.RingedToposMorphism.Iso (F₁.comp G) (F₂.comp G))
    (he : e.toGeometricIso.alpha = Functor.isoWhiskerRight a.toGeometricIso.alpha G.geometric.L) :
    e.toGeometricIso.beta = Functor.isoWhiskerLeft G.geometric.R a.toGeometricIso.beta := by
  have hsymm : e.toGeometricIso.beta.symm =
      (Functor.isoWhiskerLeft G.geometric.R a.toGeometricIso.beta).symm := by
    apply Iso.ext
    rw [Sheaf.geometricIso_beta_eq_conjugate e.toGeometricIso,
      Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso]
    change conjugateEquiv (F₂.geometric.adj.comp G.geometric.adj)
        (F₁.geometric.adj.comp G.geometric.adj) e.toGeometricIso.alpha.hom =
      Functor.whiskerLeft G.geometric.R
        (conjugateEquiv F₂.geometric.adj F₁.geometric.adj a.toGeometricIso.alpha.hom)
    rw [he]
    exact conjugateEquiv_whiskerRight F₂.geometric.adj F₁.geometric.adj G.geometric.adj _
  exact Iso.ext (congrArg Iso.inv hsymm)

private theorem ringedIso_beta_whiskerLeft
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    (F : Sheaf.RingedToposMorphism R₁ R₂)
    {G₁ G₂ : Sheaf.RingedToposMorphism R₂ R₃} (b : Sheaf.RingedToposMorphism.Iso G₁ G₂)
    (e : Sheaf.RingedToposMorphism.Iso (F.comp G₁) (F.comp G₂))
    (he : e.toGeometricIso.alpha = Functor.isoWhiskerLeft F.geometric.L b.toGeometricIso.alpha) :
    e.toGeometricIso.beta = Functor.isoWhiskerRight b.toGeometricIso.beta F.geometric.R := by
  have hsymm : e.toGeometricIso.beta.symm =
      (Functor.isoWhiskerRight b.toGeometricIso.beta F.geometric.R).symm := by
    apply Iso.ext
    rw [Sheaf.geometricIso_beta_eq_conjugate e.toGeometricIso,
      Sheaf.geometricIso_beta_eq_conjugate b.toGeometricIso]
    change conjugateEquiv (F.geometric.adj.comp G₂.geometric.adj)
        (F.geometric.adj.comp G₁.geometric.adj) e.toGeometricIso.alpha.hom =
      Functor.whiskerRight
        (conjugateEquiv G₂.geometric.adj G₁.geometric.adj b.toGeometricIso.alpha.hom) F.geometric.R
    rw [he]
    exact conjugateEquiv_whiskerLeft G₂.geometric.adj G₁.geometric.adj F.geometric.adj _
  exact Iso.ext (congrArg Iso.inv hsymm)

private theorem spEtaleComp_nat_first {A B C : Spaces.AlgSpace.{u}}
    {f₁ f₂ : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace C).toSchPseudofunctor}
    (g : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (α : f₁ ≅ f₂) :
    let hA := algebraicSpace_isDeligneMumford A
    let hB := algebraicSpace_isDeligneMumford B
    let hC := algebraicSpace_isDeligneMumford C
    Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hC hA
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f₂ g hC hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f₂ hC hB) (inducedEtaleRingedToposMorphism g hB hA) =
    Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f₁ g hC hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f₁ hC hB) (inducedEtaleRingedToposMorphism g hB hA) ≪≫
      Functor.isoWhiskerRight
        (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hC hB α))
        (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hB hA)) := by
  intro hA hB hC
  let F₁ := inducedEtaleRingedToposMorphism f₁ hC hB
  let F₂ := inducedEtaleRingedToposMorphism f₂ hC hB
  let G := inducedEtaleRingedToposMorphism g hB hA
  obtain ⟨e₁, he₁, hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F₁ F₂ G G).1
    (etaleRingedToposTwoCellIso hC hB α)
  have he₁_beta := ringedIso_beta_whiskerRight (etaleRingedToposTwoCellIso hC hB α) G e₁ he₁
  have hring :
      (etaleRingedToposTwoCellIso hC hA
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).trans
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f₂ g hC hB hA) =
      (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f₁ g hC hB hA).trans e₁ := by
    apply ringedIso_eq_of_beta_hom
    intro Q
    rw [ringedIso_trans_beta, ringedIso_trans_beta]
    simp only [Iso.trans_hom, NatTrans.comp_app, he₁_beta, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    apply ObjectProperty.hom_ext; ext T t; cases T with | op T =>
    let ψ' : (sectionPairFunctor (g.vcomp f₂) hC hA).obj V ⟶ Q :=
      ((etaleRingedToposTwoCellIso hC hA
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    let ψ'' : (sectionPairFunctor f₁ hC hB).obj V ⟶ G.geometric.R.obj Q :=
      ((@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
        f₁ g hC hB hA).toGeometricIso.beta.hom.app Q).hom.app (op V) ψ
    have hL1 := etaleCompIso_beta_hom_eval f₂ g hC hB hA Q V ψ' U s T t
    have hL2 := etaleTwoCell_beta_hom_eval hC hA
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α) Q V ψ T
      (etaleCompositeSectionPair f₂ g hC hB hA V U T s t)
    have hR1 := etaleTwoCell_beta_hom_eval hC hB α (G.geometric.R.obj Q) V ψ'' U s
    have hR2 := etaleCompIso_beta_hom_eval f₁ g hC hB hA Q V ψ U
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.v α.symm⟩ T t
    refine (hL1.trans hL2).trans (Eq.trans ?_
      ((congrArg (fun η => η.hom.app (op T) t) hR1).trans hR2).symm)
    exact congrArg (ψ.hom.app (op T)) (spSectionPair_ext (A := A) (B := C) (g.vcomp f₁) V T rfl)
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) hring
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  rw [← Iso.trans_assoc, hT, Iso.trans_assoc, hsq₁]

private theorem spEtaleComp_nat_second {A B C : Spaces.AlgSpace.{u}}
    (f : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace C).toSchPseudofunctor)
    {g₁ g₂ : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor}
    (β : g₁ ≅ g₂) :
    let hA := algebraicSpace_isDeligneMumford A
    let hB := algebraicSpace_isDeligneMumford B
    let hC := algebraicSpace_isDeligneMumford C
    Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hC hA
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f g₂ hC hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f hC hB) (inducedEtaleRingedToposMorphism g₂ hB hA) =
    Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f g₁ hC hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f hC hB) (inducedEtaleRingedToposMorphism g₁ hB hA) ≪≫
      Functor.isoWhiskerLeft
        (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism f hC hB))
        (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hB hA β)) := by
  intro hA hB hC
  let F := inducedEtaleRingedToposMorphism f hC hB
  let G₁ := inducedEtaleRingedToposMorphism g₁ hB hA
  let G₂ := inducedEtaleRingedToposMorphism g₂ hB hA
  obtain ⟨e₂, he₂, hsq₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F F G₁ G₂).2
    (etaleRingedToposTwoCellIso hB hA β)
  have he₂_beta := ringedIso_beta_whiskerLeft F (etaleRingedToposTwoCellIso hB hA β) e₂ he₂
  have hring :
      (etaleRingedToposTwoCellIso hC hA
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).trans
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f g₂ hC hB hA) =
      (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          f g₁ hC hB hA).trans e₂ := by
    apply ringedIso_eq_of_beta_hom
    intro Q
    rw [ringedIso_trans_beta, ringedIso_trans_beta]
    simp only [Iso.trans_hom, NatTrans.comp_app, he₂_beta, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    apply ObjectProperty.hom_ext; ext T t; cases T with | op T =>
    let ψ' : (sectionPairFunctor (g₂.vcomp f) hC hA).obj V ⟶ Q :=
      ((etaleRingedToposTwoCellIso hC hA
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    let ψ'' : (sectionPairFunctor f hC hB).obj V ⟶ G₁.geometric.R.obj Q :=
      ((@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
        f g₁ hC hB hA).toGeometricIso.beta.hom.app Q).hom.app (op V) ψ
    have hL1 := etaleCompIso_beta_hom_eval f g₂ hC hB hA Q V ψ' U s T t
    have hL2 := etaleTwoCell_beta_hom_eval hC hA
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f) Q V ψ T
      (etaleCompositeSectionPair f g₂ hC hB hA V U T s t)
    have hR1 := etaleTwoCell_beta_hom_eval hB hA β Q U (ψ''.hom.app (op U) s) T t
    have hR2 := etaleCompIso_beta_hom_eval f g₁ hC hB hA Q V ψ U s T
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso T.v β.symm⟩
    refine (hL1.trans hL2).trans (Eq.trans ?_ (hR1.trans hR2).symm)
    exact congrArg (ψ.hom.app (op T)) (spSectionPair_ext (A := A) (B := C) (g₁.vcomp f) V T rfl)
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) hring
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  rw [← Iso.trans_assoc, hT, Iso.trans_assoc, hsq₂]

private theorem spEtale_rightUnit {A B : Spaces.AlgSpace.{u}}
    (f : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B)) :
    let hA := algebraicSpace_isDeligneMumford A
    let hB := algebraicSpace_isDeligneMumford B
    Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace B) (ofAlgSpace A)
          (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism
          (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) hB hB)
        (inducedEtaleRingedToposMorphism f hB hA) ≪≫
      Functor.isoWhiskerRight
        (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso (ofAlgSpace B) hB) ≪≫
          Sheaf.modulePullbackIdIso.{u + 1} _)
        (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism f hB hA)) ≪≫
      Functor.leftUnitor _ =
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hB hA
        (Bicategory.rightUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
          (b := (ofAlgSpace B).toSchPseudofunctor) f)) := by
  intro hA hB
  let F := inducedEtaleRingedToposMorphism f hB hA
  let IBet := inducedEtaleRingedToposMorphism
    (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) hB hB
  let IB := Sheaf.RingedToposMorphism.id (spRing B)
  obtain ⟨e₁, he₁, hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 IBet IB F F).1
    (etaleRingedToposIdentityIso (ofAlgSpace B) hB)
  have he₁_beta := ringedIso_beta_whiskerRight
    (etaleRingedToposIdentityIso (ofAlgSpace B) hB) F e₁ he₁
  have hlu_beta : ∀ Q,
      (Sheaf.RingedToposMorphism.leftUnitor F).toGeometricIso.beta.hom.app Q = 𝟙 _ := by
    have hgen : ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        (M : Sheaf.RingedToposMorphism R₁ R₂) (Q : Sheaf J₂ (Type (u + 1))),
        (Sheaf.RingedToposMorphism.leftUnitor M).toGeometricIso.beta.hom.app Q = 𝟙 _ := by
      intro C₁ C₂ _ _ J₁ J₂ R₁ R₂ M Q
      have hinv : (Sheaf.RingedToposMorphism.leftUnitor M).toGeometricIso.beta.inv.app Q = 𝟙 _ :=
        Sheaf.ringedLeftUnitor_beta_inv_app M Q
      have hcomp := (Sheaf.RingedToposMorphism.leftUnitor M).toGeometricIso.beta.hom_inv_id_app Q
      change (Sheaf.RingedToposMorphism.leftUnitor M).toGeometricIso.beta.hom.app Q ≫
        (Sheaf.RingedToposMorphism.leftUnitor M).toGeometricIso.beta.inv.app Q = 𝟙 _ at hcomp
      exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hinv.symm).trans hcomp)
    exact hgen F
  have htri :
      etaleRingedToposTwoCellIso hB hA
          (Bicategory.rightUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
            (b := (ofAlgSpace B).toSchPseudofunctor) f) =
        (@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace B) (ofAlgSpace A)
          (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA).trans
          (e₁.trans (Sheaf.RingedToposMorphism.leftUnitor F)) := by
    apply ringedIso_eq_of_beta_hom
    intro Q
    rw [ringedIso_trans_beta, ringedIso_trans_beta, he₁_beta]
    simp only [Iso.trans_hom, NatTrans.comp_app, hlu_beta, Category.comp_id,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
    apply ObjectProperty.hom_ext; ext V ψ; cases V with | op V =>
    apply ObjectProperty.hom_ext; ext U s; cases U with | op U =>
    have hLHS := etaleTwoCell_beta_hom_eval hB hA
      (Bicategory.rightUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
        (b := (ofAlgSpace B).toSchPseudofunctor) f) Q V ψ U s
    let ψ₀ : (sectionPairFunctor (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor)
        hB hB).obj V ⟶ F.geometric.R.obj Q :=
      ((@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace B) (ofAlgSpace A)
        (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA).toGeometricIso.beta.hom.app
        Q).hom.app (op V) ψ
    have hid := dmEtaleIdIso_beta_hom_eval hB (F.geometric.R.obj Q) V ψ₀
    have hcomp := etaleCompIso_beta_hom_eval
      (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA Q V ψ
      V (dmEtaleDiagPair hB V) U s
    have hRHS :
        ((((@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace B) (ofAlgSpace A)
            (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA).toGeometricIso.beta.hom.app Q ≫
            (Functor.isoWhiskerLeft F.geometric.R
              (etaleRingedToposIdentityIso (ofAlgSpace B) hB).toGeometricIso.beta ≪≫
              F.leftUnitor.toGeometricIso.beta).hom.app Q).hom.app (op V) ψ).hom.app (op U)) s =
        ψ.hom.app (op U)
          (etaleCompositeSectionPair
            (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA V V U
            (dmEtaleDiagPair hB V) s) := by
      change ((((@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace B) (ofAlgSpace A)
            (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f hB hB hA).toGeometricIso.beta.hom.app Q ≫
            ((etaleRingedToposIdentityIso (ofAlgSpace B) hB).toGeometricIso.beta.hom.app (F.geometric.R.obj Q) ≫
              F.leftUnitor.toGeometricIso.beta.hom.app Q)).hom.app (op V) ψ).hom.app (op U)) s = _
      have hlu_eq :
          (etaleRingedToposCompositionIso
              (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f
              hB hB hA).toGeometricIso.beta.hom.app Q ≫
            (etaleRingedToposIdentityIso (ofAlgSpace B) hB).toGeometricIso.beta.hom.app
              (F.geometric.R.obj Q) ≫
            F.leftUnitor.toGeometricIso.beta.hom.app Q =
          (etaleRingedToposCompositionIso
              (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor) f
              hB hB hA).toGeometricIso.beta.hom.app Q ≫
            (etaleRingedToposIdentityIso (ofAlgSpace B) hB).toGeometricIso.beta.hom.app
              (F.geometric.R.obj Q) := by
        rw [hlu_beta]
        exact congrArg _ (Category.comp_id _)
      exact (congrArg (fun m => (m.hom.app (op V) ψ).hom.app (op U) s) hlu_eq).trans
        ((congrArg (fun η => η.hom.app (op U) s) hid).trans hcomp)
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    exact congrArg (ψ.hom.app (op U))
      (spSectionPair_ext (A := A) (B := B)
        (f.vcomp (Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor)) V U
        (by
          dsimp only [etaleCompositeSectionPair]
          rw [dmEtaleDiagPair_fst hB V]
          exact (Category.comp_id s.1).symm))
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) htri
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  have hU := (Sheaf.modulePullback_coherence.2.2.2.1 F).1
  rw [← hU] at hT
  apply Iso.ext
  have hT' := congrArg Iso.hom hT
  have hsq' := congrArg Iso.hom hsq₁
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_comp,
    Category.assoc] at hT' hsq' ⊢
  rw [hT', reassoc_of% hsq']

private theorem spEtale_leftUnit {A B : Spaces.AlgSpace.{u}}
    (f : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B)) :
    let hA := algebraicSpace_isDeligneMumford A
    let hB := algebraicSpace_isDeligneMumford B
    Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace B) (ofAlgSpace A) (ofAlgSpace A)
          f (Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor) hB hA hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f hB hA)
        (inducedEtaleRingedToposMorphism
          (Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor) hA hA) ≪≫
      Functor.isoWhiskerLeft
        (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism f hB hA))
        (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso (ofAlgSpace A) hA) ≪≫
          Sheaf.modulePullbackIdIso.{u + 1} _) ≪≫
      Functor.rightUnitor _ =
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hB hA
        (Bicategory.leftUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
          (b := (ofAlgSpace B).toSchPseudofunctor) f)) := by
  intro hA hB
  let F := inducedEtaleRingedToposMorphism f hB hA
  let IAet := inducedEtaleRingedToposMorphism
    (Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor) hA hA
  let IA := Sheaf.RingedToposMorphism.id (spRing A)
  obtain ⟨e₂, he₂, htri⟩ := etaleRingedTopos_leftUnit hB hA f
  obtain ⟨e₂', he₂', hsq₂'⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F F IAet IA).2
    (etaleRingedToposIdentityIso (ofAlgSpace A) hA)
  have heq : e₂ = e₂' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₂ e₂' (he₂.trans he₂'.symm)
  subst heq
  have hT := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) htri
  rw [mpTwoIso_trans, mpTwoIso_trans] at hT
  have hU := (Sheaf.modulePullback_coherence.2.2.2.1 F).2
  rw [← hU] at hT
  apply Iso.ext
  have hT' := congrArg Iso.hom hT
  have hsq' := congrArg Iso.hom hsq₂'
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_comp,
    Category.assoc] at hT' hsq' ⊢
  rw [hT', reassoc_of% hsq']
  rfl

private theorem spEtale_assoc {A B C D : Spaces.AlgSpace.{u}}
    (t : StackInGroupoids.Hom (ofAlgSpace C) (ofAlgSpace D))
    (r : StackInGroupoids.Hom (ofAlgSpace B) (ofAlgSpace C))
    (q : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B)) :
    let hA := algebraicSpace_isDeligneMumford A
    let hB := algebraicSpace_isDeligneMumford B
    let hC := algebraicSpace_isDeligneMumford C
    let hD := algebraicSpace_isDeligneMumford D
    let T := inducedEtaleRingedToposMorphism t hD hC
    let R := inducedEtaleRingedToposMorphism r hC hB
    let Q := inducedEtaleRingedToposMorphism q hB hA
    let pbT := Sheaf.modulePullback.{u + 1} (spRing D) (spRing C) T
    let pbR := Sheaf.modulePullback.{u + 1} (spRing C) (spRing B) R
    let pbQ := Sheaf.modulePullback.{u + 1} (spRing B) (spRing A) Q
    let cQR : Sheaf.modulePullback.{u + 1} (spRing C) (spRing A)
        (inducedEtaleRingedToposMorphism (q.vcomp r) hC hA) ≅ pbR ⋙ pbQ :=
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso r q hC hB hA) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} R Q
    let cRT : Sheaf.modulePullback.{u + 1} (spRing D) (spRing B)
        (inducedEtaleRingedToposMorphism (r.vcomp t) hD hB) ≅ pbT ⋙ pbR :=
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso t r hD hC hB) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} T R
    let c_QR_T : Sheaf.modulePullback.{u + 1} (spRing D) (spRing A)
        (inducedEtaleRingedToposMorphism ((q.vcomp r).vcomp t) hD hA) ≅
        pbT ⋙ Sheaf.modulePullback.{u + 1} (spRing C) (spRing A)
          (inducedEtaleRingedToposMorphism (q.vcomp r) hC hA) :=
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso t (q.vcomp r) hD hC hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} T (inducedEtaleRingedToposMorphism (q.vcomp r) hC hA)
    let c_Q_RT : Sheaf.modulePullback.{u + 1} (spRing D) (spRing A)
        (inducedEtaleRingedToposMorphism (q.vcomp (r.vcomp t)) hD hA) ≅
        Sheaf.modulePullback.{u + 1} (spRing D) (spRing B)
          (inducedEtaleRingedToposMorphism (r.vcomp t) hD hB) ⋙ pbQ :=
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso (r.vcomp t) q hD hB hA) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (r.vcomp t) hD hB) Q
    c_QR_T ≪≫ Functor.isoWhiskerLeft pbT cQR ≪≫ (Functor.associator pbT pbR pbQ).symm =
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hD hA (Pseudofunctor.StrongTrans.associator q r t)) ≪≫
        c_Q_RT ≪≫ Functor.isoWhiskerRight cRT pbQ := by
  intro hA hB hC hD T R Q pbT pbR pbQ cQR cRT c_QR_T c_Q_RT
  let Trt := inducedEtaleRingedToposMorphism (r.vcomp t) hD hB
  let Rqr := inducedEtaleRingedToposMorphism (q.vcomp r) hC hA
  obtain ⟨e₁, e₂, he₁, he₂, hpent⟩ := etaleRingedToposComposition_pentagon hD hC hB hA t r q
  obtain ⟨e₁', he₁', hsq₁⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 Trt (T.comp R) Q Q).1
    (etaleRingedToposCompositionIso t r hD hC hB)
  obtain ⟨e₂', he₂', hsq₂⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 T T Rqr (R.comp Q)).2
    (etaleRingedToposCompositionIso r q hC hB hA)
  have h1eq : e₁ = e₁' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₁ e₁' (he₁.trans he₁'.symm)
  have h2eq : e₂ = e₂' :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq e₂ e₂' (he₂.trans he₂'.symm)
  subst h1eq; subst h2eq
  have hAeq := Sheaf.modulePullback_coherence.2.2.1 T R Q
  have hP := congrArg (fun e => Sheaf.modulePullbackTwoIso.{u + 1} e) hpent
  rw [mpTwoIso_trans, mpTwoIso_trans, mpTwoIso_trans, mpTwoIso_trans] at hP
  apply Iso.ext
  have hP' := congrArg Iso.hom hP
  have hA' := congrArg Iso.hom hAeq
  have hsq1' := congrArg Iso.hom hsq₁
  have hsq2' := congrArg Iso.hom hsq₂
  simp only [cQR, cRT, c_QR_T, c_Q_RT, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_comp, Functor.whiskerRight_comp, Category.assoc] at hP' hA' hsq1' hsq2' ⊢
  have hA'' := congrArg (fun k => k ≫ (Functor.associator pbT pbR pbQ).inv) hA'
  simp only [Category.assoc] at hA''
  rw [← reassoc_of% hsq2', ← reassoc_of% hP', hA'', reassoc_of% hsq1']
  dsimp only [Trt, pbT, pbR, pbQ]
  rw [Iso.hom_inv_id, Category.comp_id]

private theorem cat_unit_chain {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : C}
    (c : x₀ ⟶ x₁) (n : x₁ ⟶ x₂)
    (c1 : x₂ ⟶ x₃) (c2 : x₃ ⟶ x₄)
    (c3 : x₁ ⟶ x₅) (c4 : x₅ ⟶ x₆) (w : x₆ ⟶ x₄)
    {x₇ : C} (t : x₄ ⟶ x₇) (lu : x₂ ⟶ x₇) (eq_m : x₀ ⟶ x₇)
    (hn : n ≫ c1 ≫ c2 = c3 ≫ c4 ≫ w)
    (hl : c1 ≫ c2 ≫ t = lu)
    (hc : c ≫ n ≫ lu = eq_m) :
    c ≫ c3 ≫ c4 ≫ w ≫ t = eq_m := by
  have h1 : (c3 ≫ c4 ≫ w) ≫ t = (n ≫ c1 ≫ c2) ≫ t := congrArg (· ≫ t) hn.symm
  simp only [Category.assoc] at h1
  have h2 : c3 ≫ c4 ≫ w ≫ t = n ≫ lu := by rw [h1, hl]
  rw [h2, hc]

private theorem cat_assoc_chain {C : Type*} [Category C]
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 : C}
    (c_comp : a0 ⟶ a1)
    (l1 : a1 ⟶ a2) (l2 : a2 ⟶ a3) (l3 : a3 ⟶ a4)
    (l4 : a1 ⟶ a5) (l5 : a5 ⟶ a6) (l6 : a6 ⟶ a4)
    (l7 : a4 ⟶ a7) (a_inv : a7 ⟶ a8)
    (a_cell : a2 ⟶ b1)
    (c_eq : a0 ⟶ b2) (c_qr : b2 ⟶ b3)
    (r1 : b3 ⟶ b1) (r2 : b1 ⟶ b4) (r3 : b4 ⟶ b5)
    (r4 : b3 ⟶ b6) (r5 : b6 ⟶ b7) (r6 : b7 ⟶ b5)
    (r7 : b5 ⟶ a8)
    (hL : l1 ≫ l2 ≫ l3 = l4 ≫ l5 ≫ l6)
    (hR : r1 ≫ r2 ≫ r3 = r4 ≫ r5 ≫ r6)
    (hA : l2 ≫ l3 ≫ l7 ≫ a_inv = a_cell ≫ r2 ≫ r3 ≫ r7)
    (hc : c_comp ≫ l1 ≫ a_cell = c_eq ≫ c_qr ≫ r1) :
    c_comp ≫ l4 ≫ l5 ≫ l6 ≫ l7 ≫ a_inv = c_eq ≫ c_qr ≫ r4 ≫ r5 ≫ r6 ≫ r7 := by
  have h1 : (l4 ≫ l5 ≫ l6) ≫ l7 ≫ a_inv = (l1 ≫ l2 ≫ l3) ≫ l7 ≫ a_inv :=
    congrArg (· ≫ l7 ≫ a_inv) hL.symm
  have h2 : (r1 ≫ r2 ≫ r3) ≫ r7 = (r4 ≫ r5 ≫ r6) ≫ r7 :=
    congrArg (· ≫ r7) hR
  simp only [Category.assoc] at h1 h2
  rw [h1, hA]
  have h3 := congrArg (· ≫ r2 ≫ r3 ≫ r7) hc
  simp only [Category.assoc] at h3
  rw [h3, h2]

private theorem spCompIso_assoc {A B C D : Spaces.AlgSpace.{u}}
    (q : A ⟶ B) (r : B ⟶ C) (t : C ⟶ D) :
    spCompIso (q ≫ r) t ≪≫ Functor.isoWhiskerLeft (spModPb t) (spCompIso q r) ≪≫
        (Functor.associator _ _ _).symm =
      spCongr (Category.assoc q r t) ≪≫ spCompIso q (r ≫ t) ≪≫
        Functor.isoWhiskerRight (spCompIso r t) (spModPb q) := by
  let hA := algebraicSpace_isDeligneMumford A
  let hB := algebraicSpace_isDeligneMumford B
  let hC := algebraicSpace_isDeligneMumford C
  let hD := algebraicSpace_isDeligneMumford D
  let fq : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap q.hom
  let fr : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace C).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap r.hom
  let ft : (ofAlgSpace C).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap t.hom
  let fqr : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace C).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (q ≫ r).hom
  let frt : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (r ≫ t).hom
  let f_qr_t : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap ((q ≫ r) ≫ t).hom
  let f_q_rt : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (q ≫ r ≫ t).hom
  let γqr : fqr ≅ fq ≫ fr := Pseudofunctor.ofPresheafMapComp q.hom r.hom
  let γrt : frt ≅ fr ≫ ft := Pseudofunctor.ofPresheafMapComp r.hom t.hom
  let γ_qr_t : f_qr_t ≅ fqr ≫ ft := Pseudofunctor.ofPresheafMapComp (q ≫ r).hom t.hom
  let γ_q_rt : f_q_rt ≅ fq ≫ frt := Pseudofunctor.ofPresheafMapComp q.hom (r ≫ t).hom
  let γeq : f_qr_t ≅ f_q_rt :=
    eqToIso (congrArg (fun k : A ⟶ D =>
      (Pseudofunctor.ofPresheafMap k.hom :
        (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor)) (Category.assoc q r t))
  have hcell :
      γ_qr_t ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γqr ft ≪≫
        (Pseudofunctor.StrongTrans.associator fq fr ft : (fq ≫ fr) ≫ ft ≅ fq ≫ fr ≫ ft) =
      γeq ≪≫ γ_q_rt ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fq γrt :=
    spCell_subsingleton _ _
  have hcellM := congrArg (fun γ => Sheaf.modulePullbackTwoIso.{u + 1}
    (etaleRingedToposTwoCellIso hD hA γ)) hcell
  simp only [etaleRingedToposTwoCellIso_trans, mpTwoIso_trans] at hcellM
  have hnatL := spEtaleComp_nat_second (A := A) (B := C) (C := D) ft γqr
  have hnatR := spEtaleComp_nat_first (A := A) (B := B) (C := D) fq γrt
  have hassoc := spEtale_assoc (A := A) (B := B) (C := C) (D := D) ft fr fq
  rw [spCongr_eq_twoIso (Category.assoc q r t)]
  apply Iso.ext
  have hc' := congrArg Iso.hom hcellM
  have hL' := congrArg Iso.hom hnatL
  have hR' := congrArg Iso.hom hnatR
  have hA' := congrArg Iso.hom hassoc
  simp only [spCompIso_eq, spModPb, spRinged, spRing, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_comp, Functor.whiskerRight_comp, Category.assoc] at hc' hL' hR' hA' ⊢
  dsimp only [fq, fr, ft, fqr, frt, f_qr_t, f_q_rt, γqr, γrt, γ_qr_t, γ_q_rt, γeq] at hc' hL' hR' hA' ⊢
  exact cat_assoc_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL' hR' hA' hc'

private theorem spCompIso_leftUnit {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B) :
    spCompIso (𝟙 A) q ≪≫ Functor.isoWhiskerLeft (spModPb q) (spIdIso A) ≪≫
        Functor.rightUnitor _ =
      spCongr (Category.id_comp q) := by
  let hA := algebraicSpace_isDeligneMumford A
  let hB := algebraicSpace_isDeligneMumford B
  let fq : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap q.hom
  let fid : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (𝟙 A : A ⟶ A).hom
  let fidq : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (𝟙 A ≫ q).hom
  let γid : fid ≅ 𝟙 (ofAlgSpace A).toSchPseudofunctor := Pseudofunctor.ofPresheafMapId A.obj
  let γcomp : fidq ≅ fid ≫ fq := Pseudofunctor.ofPresheafMapComp (𝟙 A : A ⟶ A).hom q.hom
  let γeq : fidq ≅ fq :=
    eqToIso (congrArg (fun k : A ⟶ B =>
      (Pseudofunctor.ofPresheafMap k.hom :
        (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)) (Category.id_comp q))
  have hcell :
      γcomp ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γid fq ≪≫
        Bicategory.leftUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
          (b := (ofAlgSpace B).toSchPseudofunctor) fq = γeq :=
    spCell_subsingleton _ _
  have hcellM := congrArg (fun γ => Sheaf.modulePullbackTwoIso.{u + 1}
    (etaleRingedToposTwoCellIso hB hA γ)) hcell
  simp only [etaleRingedToposTwoCellIso_trans, mpTwoIso_trans] at hcellM
  have hnat := spEtaleComp_nat_second (A := A) (B := A) (C := B) fq γid
  have hlu := spEtale_leftUnit (A := A) (B := B) fq
  rw [spCongr_eq_twoIso (Category.id_comp q)]
  apply Iso.ext
  have hc' := congrArg Iso.hom hcellM
  have hn' := congrArg Iso.hom hnat
  have hl' := congrArg Iso.hom hlu
  simp only [spCompIso_eq, spIdIso_eq, spModPb, spRinged, spRing, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_comp, Category.assoc] at hc' hn' hl' ⊢
  dsimp only [fq, fid, fidq, γid, γcomp, γeq] at hc' hn' hl' ⊢
  exact cat_unit_chain _ _ _ _ _ _ _ _ _ _ hn' hl' hc'

private theorem spCompIso_rightUnit {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B) :
    spCompIso q (𝟙 B) ≪≫ Functor.isoWhiskerRight (spIdIso B) (spModPb q) ≪≫
        Functor.leftUnitor _ =
      spCongr (Category.comp_id q) := by
  let hA := algebraicSpace_isDeligneMumford A
  let hB := algebraicSpace_isDeligneMumford B
  let fq : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap q.hom
  let fid : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (𝟙 B : B ⟶ B).hom
  let fqid : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (q ≫ 𝟙 B).hom
  let γid : fid ≅ 𝟙 (ofAlgSpace B).toSchPseudofunctor := Pseudofunctor.ofPresheafMapId B.obj
  let γcomp : fqid ≅ fq ≫ fid := Pseudofunctor.ofPresheafMapComp q.hom (𝟙 B : B ⟶ B).hom
  let γeq : fqid ≅ fq :=
    eqToIso (congrArg (fun k : A ⟶ B =>
      (Pseudofunctor.ofPresheafMap k.hom :
        (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)) (Category.comp_id q))
  have hcell :
      γcomp ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fq γid ≪≫
        Bicategory.rightUnitor (a := (ofAlgSpace A).toSchPseudofunctor)
          (b := (ofAlgSpace B).toSchPseudofunctor) fq = γeq :=
    spCell_subsingleton _ _
  have hcellM := congrArg (fun γ => Sheaf.modulePullbackTwoIso.{u + 1}
    (etaleRingedToposTwoCellIso hB hA γ)) hcell
  simp only [etaleRingedToposTwoCellIso_trans, mpTwoIso_trans] at hcellM
  have hnat := spEtaleComp_nat_first (A := A) (B := B) (C := B) fq γid
  have hru := spEtale_rightUnit (A := A) (B := B) fq
  rw [spCongr_eq_twoIso (Category.comp_id q)]
  apply Iso.ext
  have hc' := congrArg Iso.hom hcellM
  have hn' := congrArg Iso.hom hnat
  have hr' := congrArg Iso.hom hru
  simp only [spCompIso_eq, spIdIso_eq, spModPb, spRinged, spRing, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_comp, Category.assoc] at hc' hn' hr' ⊢
  dsimp only [fq, fid, fqid, γid, γcomp, γeq] at hc' hn' hr' ⊢
  exact cat_unit_chain _ _ _ _ _ _ _ _ _ _ hn' hr' hc'

/-- Helper: applying `spModPb` along a composite of 2 morphisms `u : A ⟶ B`, `v : B ⟶ C` to
a section `z` of `(spModPb w).obj M` (where `v ≫ w = w'`) commutes with `spCompIso`. -/
private theorem spSectionPullback_comp_three {A B C D : Spaces.AlgSpace.{u}}
    (q : A ⟶ B) (r : B ⟶ C) (t : C ⟶ D) {rt qr qrt : _}
    (hrt : r ≫ t = rt) (hqr : q ≫ r = qr) (hqrt : q ≫ r ≫ t = qrt)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (spRing D))}
    (z : chartSections ((spModPb t).obj M)) :
    ((spCongr (by rw [← hrt, hqrt] : q ≫ rt = qrt)).hom.app M).val.app (op (identityChart A))
      (((spCompIso q rt).inv.app M).val.app (op (identityChart A))
        (spSectionPullback q
          (((spCongr hrt).hom.app M).val.app (op (identityChart B))
            (((spCompIso r t).inv.app M).val.app (op (identityChart B))
              (spSectionPullback r z))))) =
    ((spCongr (by rw [← hqr, Category.assoc, hqrt] : qr ≫ t = qrt)).hom.app M).val.app
        (op (identityChart A))
      (((spCompIso qr t).inv.app M).val.app (op (identityChart A))
        (spSectionPullback qr z)) := by
  subst hrt; subst hqr; subst hqrt
  rw [spSectionPullback_naturality, spSectionPullback_naturality]
  have hassoc := congrArg
    (fun i => i.inv.app M ≫ (spCongr (Category.assoc q r t)).hom.app M)
    (spCompIso_assoc q r t)
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_inv, Functor.associator_hom_app, Category.id_comp, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id] at hassoc
  have h1 := sheafMod_hom_apply hassoc (op (identityChart A))
    (spSectionPullback q (spSectionPullback r z))
  simp only [Stacks.Root.SheafOfModules.comp_val_app_apply] at h1
  have hcongr_id : (spCongr (rfl : r ≫ t = r ≫ t)).hom.app M = 𝟙 _ := by
    simp only [spCongr_eq, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  rw [hcongr_id, CategoryTheory.Functor.map_id, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]
  have hcongr_top : (spCongr (rfl : q ≫ r ≫ t = q ≫ r ≫ t)).hom.app M = 𝟙 _ := by
    simp only [spCongr_eq, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  have hqr_comp := spSectionPullback_comp q r (M := (spModPb t).obj M) z
  have hci := sheafMod_hom_apply ((spCompIso q r).hom_inv_id_app ((spModPb t).obj M))
    (op (identityChart A)) (spSectionPullback (q ≫ r) z)
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at hci
  rw [sheafMod_hom_apply hcongr_top, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]
  exact h1.symm.trans (congrArg
    (((spCongr (Category.assoc q r t)).hom.app M).val.app (op (identityChart A)))
    (congrArg (((spCompIso (q ≫ r) t).inv.app M).val.app (op (identityChart A)))
      ((congrArg (((spCompIso q r).inv.app ((spModPb t).obj M)).val.app (op (identityChart A)))
        hqr_comp.symm).trans hci)))

private theorem spSplit_left {W U : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (σ : W ⟶ U) (hσ : σ ≫ p = 𝟙 W) (x : chartSections MW) :
    ((spIdIso W).hom.app MW).val.app (op (identityChart W))
      (((spCongr hσ).hom.app MW).val.app (op (identityChart W))
        (((spCompIso σ p).inv.app MW).val.app (op (identityChart W))
          (spSectionPullback σ (spSectionPullback p x)))) = x := by
  rw [← spSectionPullback_comp σ p x]
  have hci := sheafMod_hom_apply ((spCompIso σ p).hom_inv_id_app MW)
    (op (identityChart W)) (spSectionPullback (σ ≫ p) x)
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at hci
  rw [hci, spSectionPullback_congr hσ x, spSectionPullback_id W x]

private theorem spSplit_id_comp {W U : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (u : chartSections ((spModPb p).obj MW)) :
    ((spCongr (Category.id_comp p)).hom.app MW).val.app (op (identityChart U))
      (((spCompIso (𝟙 U) p).inv.app MW).val.app (op (identityChart U))
        (spSectionPullback (𝟙 U) u)) = u := by
  have hlu_eq := congrArg
    (fun i => i.inv.app MW ≫ (spCongr (Category.id_comp p)).hom.app MW)
    (spCompIso_leftUnit p)
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Category.id_comp,
    Category.assoc, Iso.inv_hom_id_app] at hlu_eq
  have hlu := sheafMod_hom_apply hlu_eq (op (identityChart U)) u
  simp only [Stacks.Root.SheafOfModules.comp_val_app_apply, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at hlu
  have hhi := sheafMod_hom_apply ((spIdIso U).hom_inv_id_app ((spModPb p).obj MW))
    (op (identityChart U)) (spSectionPullback (𝟙 U) u)
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply, Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply, spSectionPullback_id U u] at hhi
  rw [← hhi, hlu]

private theorem spSplit_comp_id {W U : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (z : chartSections ((spModPb (𝟙 W)).obj MW)) :
    ((spCongr (Category.comp_id p)).hom.app MW).val.app (op (identityChart U))
      (((spCompIso p (𝟙 W)).inv.app MW).val.app (op (identityChart U))
        (spSectionPullback p z)) =
      spSectionPullback p (((spIdIso W).hom.app MW).val.app (op (identityChart W)) z) := by
  rw [spSectionPullback_naturality p ((spIdIso W).hom.app MW) z]
  have hru_hom := congrArg
    (fun i => (spCompIso p (𝟙 W)).inv.app MW ≫ i.hom.app MW)
    (spCompIso_rightUnit p)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp] at hru_hom
  dsimp only [Functor.id_obj] at hru_hom
  have hru_hom' : (spModPb p).map ((spIdIso W).hom.app MW) =
      (spCompIso p (𝟙 W)).inv.app MW ≫ (spCongr (Category.comp_id p)).hom.app MW := by
    rw [← Category.comp_id ((spModPb p).map ((spIdIso W).hom.app MW))]
    exact hru_hom
  have hru_app := sheafMod_hom_apply hru_hom' (op (identityChart U)) (spSectionPullback p z)
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply] at hru_app
  exact hru_app.symm

private theorem spSplit_abstract {W U E : Spaces.AlgSpace.{u}}
    {S0 : Type (u + 1)} (T : ∀ A : Spaces.AlgSpace.{u}, (A ⟶ W) → Type (u + 1))
    (pull : ∀ {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W},
      q ≫ r = qr → T B r → T A qr)
    (p : U ⟶ W) (d₀ d₁ : E ⟶ U) (pE : E ⟶ W) (σ : W ⟶ U) (g : U ⟶ E)
    (hd₀ : d₀ ≫ p = pE) (hd₁ : d₁ ≫ p = pE)
    (hσ : σ ≫ p = 𝟙 W) (hg₀ : g ≫ d₀ = 𝟙 U) (hg₁ : g ≫ d₁ = p ≫ σ)
    (hgpE : g ≫ pE = p)
    (hpull0 : ∀ u, pull g hgpE (pull d₀ hd₀ u) = pull (𝟙 U) (Category.id_comp p) u)
    (hpull1 : ∀ u, pull g hgpE (pull d₁ hd₁ u) = pull p (Category.comp_id p) (pull σ hσ u))
    (hpullId : ∀ u, pull (𝟙 U) (Category.id_comp p) u = u)
    (pb0 : S0 → T U p) (idW : T W (𝟙 W) → S0)
    (hleft : ∀ x, idW (pull σ hσ (pb0 x)) = x)
    (hcompId : ∀ z, pull p (Category.comp_id p) z = pb0 (idW z))
    {SW SU SE : Type (u + 1)}
    (eW : SW ≃ S0) (eU : SU ≃ T U p) (eE : SE ≃ T E pE)
    (pb : SW → SU) (res₀ res₁ : SU → SE)
    (hpb : ∀ x, eU (pb x) = pb0 (eW x))
    (hres₀ : ∀ y, eE (res₀ y) = pull d₀ hd₀ (eU y))
    (hres₁ : ∀ y, eE (res₁ y) = pull d₁ hd₁ (eU y)) :
    ∃ (s : SU → SW) (r : SE → SU),
      (∀ x, s (pb x) = x) ∧
      (∀ y, r (res₀ y) = y) ∧
      (∀ y, r (res₁ y) = pb (s y)) := by
  refine ⟨fun y => eW.symm (idW (pull σ hσ (eU y))),
    fun z => eU.symm (pull g hgpE (eE z)), ?_, ?_, ?_⟩
  · intro x; dsimp only; rw [hpb, hleft, Equiv.symm_apply_apply]
  · intro y; dsimp only; rw [hres₀, hpull0, hpullId, Equiv.symm_apply_apply]
  · intro y; dsimp only; rw [hres₁, hpull1, hcompId]
    exact eU.symm_apply_eq.mpr (by rw [hpb, Equiv.apply_symm_apply])

noncomputable def spPull {W A B : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (h : q ≫ r = qr)
    (z : chartSections ((spModPb r).obj MW)) : chartSections ((spModPb qr).obj MW) :=
  ((spCongr h).hom.app MW).val.app (op (identityChart A))
    (((spCompIso q r).inv.app MW).val.app (op (identityChart A)) (spSectionPullback q z))

theorem spPull_eq {W A B : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (h : q ≫ r = qr)
    (z : chartSections ((spModPb r).obj MW)) :
    spPull MW q h z =
      ((spCongr h).hom.app MW).val.app (op (identityChart A))
        (((spCompIso q r).inv.app MW).val.app (op (identityChart A)) (spSectionPullback q z)) := by
  rw [spPull]

/-- Two successive restrictions of a chart section agree with restriction along
any specified composite, including the transports over the base. -/
theorem spPull_comp {W A B C : Spaces.AlgSpace.{u}}
    (M : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) (r : B ⟶ C) {t : C ⟶ W} {rt : B ⟶ W} {qr : A ⟶ C} {qrt : A ⟶ W}
    (hr : r ≫ t = rt) (hq : q ≫ rt = qrt) (hc : q ≫ r = qr) (ht : qr ≫ t = qrt)
    (z : chartSections ((spModPb t).obj M)) :
    spPull M q hq (spPull M r hr z) = spPull M qr ht z := by
  rw [spPull_eq, spPull_eq, spPull_eq]
  exact spSectionPullback_comp_three q r t hr hc (by rw [hr, hq]) z

/-- Restricting a chart section along the identity does nothing. -/
theorem spPull_id {W A : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (r : A ⟶ W) (h : 𝟙 A ≫ r = r) (z : chartSections ((spModPb r).obj MW)) :
    spPull MW (𝟙 A) h z = z :=
  (spPull_eq MW (𝟙 A) h z).trans (spSplit_id_comp MW r z)

private theorem spSplit_pull0 {W U E : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (d₀ : E ⟶ U) (pE : E ⟶ W) (g : U ⟶ E)
    (hd₀ : d₀ ≫ p = pE) (hg₀ : g ≫ d₀ = 𝟙 U)
    (hgpE : g ≫ pE = p) (u : chartSections ((spModPb p).obj MW)) :
    spPull MW g hgpE (spPull MW d₀ hd₀ u) = spPull MW (𝟙 U) (Category.id_comp p) u := by
  have h := spSectionPullback_comp_three g d₀ p hd₀ hg₀
    (by rw [← Category.assoc, hg₀, Category.id_comp]) u
  rw [spPull_eq, spPull_eq, spPull_eq]
  exact h

private theorem spSplit_pull1 {W U E : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (d₁ : E ⟶ U) (pE : E ⟶ W) (σ : W ⟶ U) (g : U ⟶ E)
    (hd₁ : d₁ ≫ p = pE) (hσ : σ ≫ p = 𝟙 W) (hg₁ : g ≫ d₁ = p ≫ σ)
    (hgpE : g ≫ pE = p) (u : chartSections ((spModPb p).obj MW)) :
    spPull MW g hgpE (spPull MW d₁ hd₁ u) = spPull MW p (Category.comp_id p) (spPull MW σ hσ u) := by
  have h1 := spSectionPullback_comp_three g d₁ p hd₁ hg₁
    (by rw [← Category.assoc, hg₁, Category.assoc, hσ, Category.comp_id]) u
  have h2 := spSectionPullback_comp_three p σ p hσ rfl
    (by rw [hσ, Category.comp_id]) u
  rw [spPull_eq, spPull_eq, spPull_eq, spPull_eq]
  exact h1.trans h2.symm

theorem spSectionPullback_split {W U E : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (d₀ d₁ : E ⟶ U) (pE : E ⟶ W) (σ : W ⟶ U) (g : U ⟶ E)
    (hd₀ : d₀ ≫ p = pE) (hd₁ : d₁ ≫ p = pE)
    (hσ : σ ≫ p = 𝟙 W) (hg₀ : g ≫ d₀ = 𝟙 U) (hg₁ : g ≫ d₁ = p ≫ σ)
    {SW SU SE : Type (u + 1)}
    (eW : SW ≃ chartSections MW)
    (eU : SU ≃ chartSections ((spModPb p).obj MW))
    (eE : SE ≃ chartSections ((spModPb pE).obj MW))
    (pb : SW → SU) (res₀ res₁ : SU → SE)
    (hpb : ∀ x, eU (pb x) = spSectionPullback p (eW x))
    (hres₀ : ∀ y, eE (res₀ y) =
      ((spCongr hd₀).hom.app MW).val.app (op (identityChart E))
        (((spCompIso d₀ p).inv.app MW).val.app (op (identityChart E))
          (spSectionPullback d₀ (eU y))))
    (hres₁ : ∀ y, eE (res₁ y) =
      ((spCongr hd₁).hom.app MW).val.app (op (identityChart E))
        (((spCompIso d₁ p).inv.app MW).val.app (op (identityChart E))
          (spSectionPullback d₁ (eU y)))) :
    ∃ (s : SU → SW) (r : SE → SU),
      (∀ x, s (pb x) = x) ∧
      (∀ y, r (res₀ y) = y) ∧
      (∀ y, r (res₁ y) = pb (s y)) := by
  have hgpE : g ≫ pE = p := by rw [← hd₀, ← Category.assoc, hg₀, Category.id_comp]
  have hres₀' : ∀ y, eE (res₀ y) = spPull MW d₀ hd₀ (eU y) :=
    fun y => (hres₀ y).trans (spPull_eq MW d₀ hd₀ (eU y)).symm
  have hres₁' : ∀ y, eE (res₁ y) = spPull MW d₁ hd₁ (eU y) :=
    fun y => (hres₁ y).trans (spPull_eq MW d₁ hd₁ (eU y)).symm
  refine ⟨fun y => eW.symm (((spIdIso W).hom.app MW).val.app (op (identityChart W))
      (spPull MW σ hσ (eU y))),
    fun z => eU.symm (spPull MW g hgpE (eE z)), ?_, ?_, ?_⟩
  · intro x
    exact (congrArg eW.symm ((congrArg (fun z => ((spIdIso W).hom.app MW).val.app
      (op (identityChart W)) (spPull MW σ hσ z)) (hpb x)).trans
        ((congrArg (((spIdIso W).hom.app MW).val.app (op (identityChart W)))
          (spPull_eq MW σ hσ (spSectionPullback p (eW x)))).trans
          (spSplit_left MW p σ hσ (eW x))))).trans (eW.symm_apply_apply x)
  · intro y
    exact (congrArg eU.symm ((congrArg (spPull MW g hgpE) (hres₀' y)).trans
      ((spSplit_pull0 MW p d₀ pE g hd₀ hg₀ hgpE (eU y)).trans
        ((spPull_eq MW (𝟙 U) (Category.id_comp p) (eU y)).trans
          (spSplit_id_comp MW p (eU y)))))).trans (eU.symm_apply_apply y)
  · intro y
    have h1 := (congrArg (spPull MW g hgpE) (hres₁' y)).trans
      ((spSplit_pull1 MW p d₁ pE σ g hd₁ hσ hg₁ hgpE (eU y)).trans
        ((spPull_eq MW p (Category.comp_id p) (spPull MW σ hσ (eU y))).trans
          (spSplit_comp_id MW p (spPull MW σ hσ (eU y)))))
    exact (congrArg eU.symm h1).trans (eU.symm_apply_eq.mpr
      ((hpb (eW.symm (((spIdIso W).hom.app MW).val.app (op (identityChart W))
        (spPull MW σ hσ (eU y))))).trans
        (congrArg (spSectionPullback p) (eW.apply_symm_apply _))).symm)


end HodgeAtoms.Stack

