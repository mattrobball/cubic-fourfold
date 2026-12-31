module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import StacksFrontier.AlgebraicGeometry.Quot.CoherentStackHomGlue

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Component form of the section-pair pasting identity: at a scheme point, pasting
and then whiskering by the two-cell equals whiskering the first pair by the two-cell
and then pasting, by naturality of the two-cell. -/
private theorem twoCellWhiskerComp_component {X Y₁ Y₂ Y₀ : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY₁ : IsDeligneMumford Y₁) (hY₂ : IsDeligneMumford Y₂)
    (hY₀ : IsDeligneMumford Y₀) (p₂ : Y₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Sb : Y₁.toSchPseudofunctor ⟶ Y₂.toSchPseudofunctor)
    (Sa : Y₀.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor)
    {p₁ : Y₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : p₁ ≅ Sb.vcomp p₂)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y₁.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y₀.toSchPseudofunctor)
    (s : (sectionPairPresheaf p₁ V hX hY₁).obj (op U))
    (t : (sectionPairPresheaf Sa U hY₁ hY₀).obj (op W))
    (T : LocallyDiscrete AlgebraicGeometry.Schemeᵒᵖ)
    (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T) :
    (((etaleCompositeSectionPair p₁ Sa hX hY₁ hY₀ V U W s t).2 ≪≫
      Bicategory.whiskerLeftIso W.v
        (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
          X.toSchPseudofunctor Sa _ _ γ)).hom.as.app T).toNatTrans.app x =
    ((etaleCompositeSectionPair (Sb.vcomp p₂) Sa hX hY₁ hY₀ V U W
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.v γ⟩ t).2.hom.as.app T).toNatTrans.app x := by
  simp only [Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
  rw [etaleCompositeSectionPair_snd_app p₁ Sa hX hY₁ hY₀ V U W s t T x,
    etaleCompositeSectionPair_snd_app (Sb.vcomp p₂) Sa hX hY₁ hY₀ V U W
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.v γ⟩ t T x]
  simp only [Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·)
      ((γ.hom.as.app T).toNatTrans.naturality ((t.2.hom.as.app T).toNatTrans.app x))).trans
      (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary pasting identity for section-pair functors: pasting with `Sa` and then
modifying by the whiskered two-cell equals modifying by the two-cell and then pasting. -/
private theorem twoCellWhiskerComp_pair {X Y₁ Y₂ Y₀ : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY₁ : IsDeligneMumford Y₁) (hY₂ : IsDeligneMumford Y₂)
    (hY₀ : IsDeligneMumford Y₀) (p₂ : Y₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Sb : Y₁.toSchPseudofunctor ⟶ Y₂.toSchPseudofunctor)
    (Sa : Y₀.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor)
    {p₁ : Y₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : p₁ ≅ Sb.vcomp p₂)
    {βγ : sectionPairFunctor p₁ hX hY₁ ≅ sectionPairFunctor (Sb.vcomp p₂) hX hY₁}
    (hβγ : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject Y₁.toSchPseudofunctor)
      (s : (sectionPairPresheaf p₁ V hX hY₁).obj (op W)),
      ((βγ.hom.app V).hom.app (op W)) s =
        ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ⟩)
    {βw : sectionPairFunctor (Sa ≫ p₁) hX hY₀ ≅
      sectionPairFunctor (Sa ≫ (Sb.vcomp p₂)) hX hY₀}
    (hβw : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject Y₀.toSchPseudofunctor)
      (s : (sectionPairPresheaf (Sa ≫ p₁) V hX hY₀).obj (op W)),
      ((βw.hom.app V).hom.app (op W)) s =
        ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v
          (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
            X.toSchPseudofunctor Sa _ _ γ)⟩) :
    (NatIso.ofComponents
      (fun V => haveI := (etaleCompositionSectionPairLaws p₁ Sa hX hY₁ hY₀).2 V
        asIso (etaleCompositionOnRepresentable p₁ Sa hX hY₁ hY₀ V))
      (fun a => (etaleCompositionSectionPairLaws p₁ Sa hX hY₁ hY₀).1 a)) ≪≫ βw =
    Functor.isoWhiskerRight βγ (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L ≪≫
      (NatIso.ofComponents
        (fun V => haveI := (etaleCompositionSectionPairLaws (Sb.vcomp p₂) Sa hX hY₁ hY₀).2 V
          asIso (etaleCompositionOnRepresentable (Sb.vcomp p₂) Sa hX hY₁ hY₀ V))
        (fun a => (etaleCompositionSectionPairLaws (Sb.vcomp p₂) Sa hX hY₁ hY₀).1 a))  := by
  let Q₀ := sectionPairFunctor Sa hY₁ hY₀
  let L := uliftYoneda.{u + 1}.leftKanExtension Q₀
  let adj : L ⊣ Presheaf.restrictedULiftYoneda.{u + 1} Q₀ :=
    Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
      (uliftYoneda.{u + 1}.leftKanExtensionUnit Q₀)
  have hτ : ∀ (f : Y₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (U : (AlgebraicSpaceEtaleObject Y₁.toSchPseudofunctor)ᵒᵖ)
      (s : (sectionPairPresheaf f V hX hY₁).obj U),
      (adj.homEquiv _ _ (etaleCompositionOnRepresentable f Sa hX hY₁ hY₀ V)).app U s =
        ULift.up (etaleComposeOnSectionPair f Sa hX hY₁ hY₀ V U.unop s) := by
    intro f V U s
    change (adj.homEquiv _ _ ((adj.homEquiv _ _).symm _)).app U s = _
    erw [Equiv.apply_symm_apply]
    rfl
  apply Iso.ext
  apply NatTrans.ext
  funext V
  change etaleCompositionOnRepresentable p₁ Sa hX hY₁ hY₀ V ≫ βw.hom.app V =
    L.map (βγ.hom.app V).hom ≫
      etaleCompositionOnRepresentable (Sb.vcomp p₂) Sa hX hY₁ hY₀ V
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
  ext U s
  have hs' : ((βγ.hom.app V).hom.app U) s =
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.unop.v γ⟩ := hβγ V U.unop s
  change ((Presheaf.restrictedULiftYoneda Q₀).map (βw.hom.app V)).app U
      ((adj.homEquiv _ _ (etaleCompositionOnRepresentable p₁ Sa hX hY₁ hY₀ V)).app U s) =
    (adj.homEquiv _ _ (etaleCompositionOnRepresentable (Sb.vcomp p₂) Sa hX hY₁ hY₀ V)).app U
      (((βγ.hom.app V).hom.app U) s)
  rw [hτ p₁ V U s, hτ (Sb.vcomp p₂) V U (((βγ.hom.app V).hom.app U) s),
    Presheaf.restrictedULiftYoneda_map_app]
  change ULift.up ((etaleComposeOnSectionPair p₁ Sa hX hY₁ hY₀ V U.unop s) ≫
      βw.hom.app V) =
    ULift.up (etaleComposeOnSectionPair (Sb.vcomp p₂) Sa hX hY₁ hY₀ V U.unop
      (((βγ.hom.app V).hom.app U) s))
  rw [hs']
  refine congrArg ULift.up ?_
  apply ObjectProperty.hom_ext
  ext W t
  have hL : ((etaleComposeOnSectionPair p₁ Sa hX hY₁ hY₀ V U.unop s ≫
        βw.hom.app V).hom.app W) t =
      ⟨t.1 ≫ s.1, (etaleCompositeSectionPair p₁ Sa hX hY₁ hY₀ V U.unop W.unop s t).2 ≪≫
        Bicategory.whiskerLeftIso W.unop.v
          (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
            X.toSchPseudofunctor Sa _ _ γ)⟩ :=
    hβw V W.unop (etaleCompositeSectionPair p₁ Sa hX hY₁ hY₀ V U.unop W.unop s t)
  have hR : (etaleComposeOnSectionPair (Sb.vcomp p₂) Sa hX hY₁ hY₀ V U.unop
        ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.unop.v γ⟩).hom.app W t =
      etaleCompositeSectionPair (Sb.vcomp p₂) Sa hX hY₁ hY₀ V U.unop W.unop
        ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso U.unop.v γ⟩ t := rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext x
  exact twoCellWhiskerComp_component hX hY₁ hY₂ hY₀ p₂ Sb Sa γ V U.unop W.unop s t T x

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering an invertible 2-cell by a morphism of Deligne–Mumford stacks commutes
with the composition comparison of induced étale ringed topoi, at the level of
inverse-image isomorphisms: first composing with the first factor and then whiskering
the two-cell comparison by the inverse image of the second map equals first whiskering
the 2-cell and then composing. -/
@[blueprint "etale_two_cell_whisker_comp_alpha"]
theorem etaleTwoCellWhiskerComp_alpha {X Y₁ Y₂ Y₀ : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY₁ : IsDeligneMumford Y₁) (hY₂ : IsDeligneMumford Y₂)
    (hY₀ : IsDeligneMumford Y₀) (p₂ : Y₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Sb : Y₁.toSchPseudofunctor ⟶ Y₂.toSchPseudofunctor)
    (Sa : Y₀.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor)
    {p₁ : Y₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : p₁ ≅ Sb.vcomp p₂) :
    (etaleRingedToposCompositionIso p₁ Sa hX hY₁ hY₀).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight
          (etaleRingedToposTwoCellIso hX hY₁ γ).toGeometricIso.alpha
          (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L =
      (etaleRingedToposTwoCellIso hX hY₀
        (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
          X.toSchPseudofunctor Sa _ _ γ)).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso (Sb.vcomp p₂) Sa hX hY₁ hY₀).toGeometricIso.alpha := by
  have hcomp₁ : (etaleRingedToposCompositionIso p₁ Sa hX hY₁ hY₀).toGeometricIso.alpha =
      etaleCompositionGeometricInverseImageIso p₁ Sa hX hY₁ hY₀ :=
    etaleRingedToposCompositionIso_toGeometricIso_alpha p₁ Sa hX hY₁ hY₀
  have hcomp₂ : (etaleRingedToposCompositionIso (Sb.vcomp p₂) Sa hX hY₁ hY₀).toGeometricIso.alpha =
      etaleCompositionGeometricInverseImageIso (Sb.vcomp p₂) Sa hX hY₁ hY₀ :=
    etaleRingedToposCompositionIso_toGeometricIso_alpha (Sb.vcomp p₂) Sa hX hY₁ hY₀
  obtain ⟨βγ, hβγ, hγ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY₁ γ
  haveI : (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.IsLeftAdjoint :=
    (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.adj.isLeftAdjoint
  obtain ⟨βw, hβw, hw⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY₀
    (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
      X.toSchPseudofunctor Sa _ _ γ)
  have hγa : (etaleRingedToposTwoCellIso hX hY₁ γ).toGeometricIso.alpha =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso βγ) := by
    rw [hγ]
    exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  have hwa : (etaleRingedToposTwoCellIso hX hY₀
        (@Bicategory.whiskerLeftIso _ _ Y₀.toSchPseudofunctor Y₁.toSchPseudofunctor
          X.toSchPseudofunctor Sa _ _ γ)).toGeometricIso.alpha =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso βw) := by
    rw [hw]
    exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  let e₁ : sectionPairFunctor p₁ hX hY₁ ⋙
        (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L ≅
      sectionPairFunctor (Sa ≫ p₁) hX hY₀ :=
    NatIso.ofComponents
      (fun V => haveI := (etaleCompositionSectionPairLaws p₁ Sa hX hY₁ hY₀).2 V
        asIso (etaleCompositionOnRepresentable p₁ Sa hX hY₁ hY₀ V))
      (fun a => (etaleCompositionSectionPairLaws p₁ Sa hX hY₁ hY₀).1 a)
  let e₂ : sectionPairFunctor (Sb.vcomp p₂) hX hY₁ ⋙
        (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L ≅
      sectionPairFunctor (Sa ≫ (Sb.vcomp p₂)) hX hY₀ :=
    NatIso.ofComponents
      (fun V => haveI := (etaleCompositionSectionPairLaws (Sb.vcomp p₂) Sa hX hY₁ hY₀).2 V
        asIso (etaleCompositionOnRepresentable (Sb.vcomp p₂) Sa hX hY₁ hY₀ V))
      (fun a => (etaleCompositionSectionPairLaws (Sb.vcomp p₂) Sa hX hY₁ hY₀).1 a)
  have hform₁ : etaleCompositionGeometricInverseImageIso p₁ Sa hX hY₁ hY₀ =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso e₁.symm ≪≫
          (((inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.lanCompIsoOfPreserves
            uliftYoneda.{u + 1}).app (sectionPairFunctor p₁ hX hY₁)).symm) ≪≫
        (Functor.associator _ _ _).symm := by
    rfl
  have hpair := twoCellWhiskerComp_pair hX hY₁ hY₂ hY₀ p₂ Sb Sa γ hβγ hβw
  have hnat :
      (((inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.lanCompIsoOfPreserves
          uliftYoneda.{u + 1}).app (sectionPairFunctor p₁ hX hY₁)).symm ≪≫
        Functor.isoWhiskerRight (uliftYoneda.{u + 1}.lan.mapIso βγ)
          (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L =
      uliftYoneda.{u + 1}.lan.mapIso
          (Functor.isoWhiskerRight βγ (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L) ≪≫
        (((inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.lanCompIsoOfPreserves
          uliftYoneda.{u + 1}).app (sectionPairFunctor (Sb.vcomp p₂) hX hY₁)).symm := by
    apply Iso.ext
    have h := ((inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.lanCompIsoOfPreserves
      uliftYoneda.{u + 1}).inv.naturality βγ.hom
    simpa using h.symm
  have hform₂ : etaleCompositionGeometricInverseImageIso (Sb.vcomp p₂) Sa hX hY₁ hY₀ =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso e₂.symm ≪≫
          (((inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L.lanCompIsoOfPreserves
            uliftYoneda.{u + 1}).app (sectionPairFunctor (Sb.vcomp p₂) hX hY₁)).symm) ≪≫
        (Functor.associator _ _ _).symm := by
    rfl
  have hpair' : e₁.symm ≪≫
      Functor.isoWhiskerRight βγ (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L =
      βw ≪≫ e₂.symm :=
    congrArg Iso.symm
      (Stacks.CategoryTheory.Iso.trans_symm_eq_of_symm_trans_eq e₁.symm βw
        (Functor.isoWhiskerRight βγ (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L).symm
        e₂ hpair)
  have hexch : (Functor.associator
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.obj (sectionPairFunctor p₁ hX hY₁))
        (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso βγ))
        (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L =
    Functor.isoWhiskerLeft (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
      (Functor.isoWhiskerRight (uliftYoneda.{u + 1}.lan.mapIso βγ)
        (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L) ≪≫
    (Functor.associator (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
      (uliftYoneda.{u + 1}.lan.obj (sectionPairFunctor (Sb.vcomp p₂) hX hY₁))
      (inducedEtaleRingedToposMorphism Sa hY₁ hY₀).geometric.L).symm := by
    apply Iso.ext
    apply NatTrans.ext
    funext Z
    simp
  rw [hcomp₁, hcomp₂, hγa, hwa, hform₁, hform₂]
  simp only [Functor.isoWhiskerLeft_trans, Iso.trans_assoc]
  rw [hexch]
  simp only [← Functor.isoWhiskerLeft_trans_assoc]
  congr 1
  congr 1
  rw [hnat]
  simp only [← Iso.trans_assoc]
  rw [← Functor.mapIso_trans, ← Functor.mapIso_trans, hpair']

end HodgeAtoms.Stack
