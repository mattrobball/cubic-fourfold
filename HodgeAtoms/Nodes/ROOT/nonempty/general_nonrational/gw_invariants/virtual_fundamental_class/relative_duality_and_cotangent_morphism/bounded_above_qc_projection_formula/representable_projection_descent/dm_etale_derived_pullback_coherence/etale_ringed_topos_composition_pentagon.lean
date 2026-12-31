module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem ringedIso_eq_of_beta_hom
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {M N : Sheaf.RingedToposMorphism R S}
    {a b : Sheaf.RingedToposMorphism.Iso M N}
    (h : ∀ B, a.toGeometricIso.beta.hom.app B = b.toGeometricIso.beta.hom.app B) :
    a = b := by
  have hβ : a.toGeometricIso.beta = b.toGeometricIso.beta := by
    apply Iso.ext; apply NatTrans.ext; funext B; exact h B
  have hα : a.toGeometricIso.alpha = b.toGeometricIso.alpha := by
    have hconj : conjugateIsoEquiv M.geometric.adj N.geometric.adj a.toGeometricIso.alpha.symm =
        conjugateIsoEquiv M.geometric.adj N.geometric.adj b.toGeometricIso.alpha.symm := by
      rw [← Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso,
        ← Sheaf.geometricIso_beta_eq_conjugate b.toGeometricIso, hβ]
    exact by simpa only [Iso.symm_symm_eq] using
      congrArg Iso.symm ((conjugateIsoEquiv M.geometric.adj N.geometric.adj).injective hconj)
  apply Sheaf.RingedToposMorphism.Iso.ext
  cases h1 : a.toGeometricIso
  cases h2 : b.toGeometricIso
  rw [h1, h2] at hα hβ
  dsimp only at hα hβ
  subst hα; subst hβ; rfl

set_option backward.isDefEq.respectTransparency false in
theorem ringedIso_trans_beta
    {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {M₁ M₂ M₃ : Sheaf.RingedToposMorphism R₁ R₂}
    (a : Sheaf.RingedToposMorphism.Iso M₁ M₂) (b : Sheaf.RingedToposMorphism.Iso M₂ M₃) :
    (a.trans b).toGeometricIso.beta = a.toGeometricIso.beta ≪≫ b.toGeometricIso.beta := by
  rw [Sheaf.geometricIso_beta_eq_conjugate, Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso,
    Sheaf.geometricIso_beta_eq_conjugate b.toGeometricIso,
    Sheaf.RingedToposMorphism.Iso.trans_alpha]
  apply Iso.ext
  exact (conjugateEquiv_comp M₁.geometric.adj M₂.geometric.adj M₃.geometric.adj
    a.toGeometricIso.alpha.inv b.toGeometricIso.alpha.inv).symm

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem etale_adj_homEquiv_app
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (S : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (T : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))
    (φ : (inducedEtaleGeometricMorphism f hX hY).L.obj S ⟶ T)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (x : S.obj.obj (op V)) :
    (((inducedEtaleGeometricMorphism f hX hY).adj.homEquiv S T φ).hom.app (op V) x :
        (sectionPairFunctor f hX hY).obj V ⟶ T) =
      (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor f hX hY)).app V ≫
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor f hX hY)).map
          (uliftYonedaEquiv.symm x) ≫ φ := by
  let P := sectionPairFunctor f hX hY
  let F := inducedEtaleGeometricMorphism f hX hY
  have h0 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
    (L := uliftYoneda.{u + 1}.leftKanExtension P)
    (uliftYoneda.{u + 1}.leftKanExtensionUnit P) (P := S.obj) (Y := T) φ (Z := op V) x
  let comm2 : 𝟭 _ ⋙ Presheaf.restrictedULiftYoneda.{u + 1} P ≅
      F.R ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
    (Presheaf.restrictedULiftYoneda.{u + 1} P).leftUnitor.trans
      (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1})
        ((Functor.whiskeringLeft (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ
          (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))ᵒᵖ
          (Type (u + 1))).obj P.op))
  have h1 := Adjunction.restrictFullyFaithful_homEquiv_apply
    (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
      (L := uliftYoneda.{u + 1}.leftKanExtension P)
      (uliftYoneda.{u + 1}.leftKanExtensionUnit P))
    (fullyFaithfulSheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (Functor.FullyFaithful.id (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))))
    ((sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
      uliftYoneda.{u + 1}.leftKanExtension P).rightUnitor.symm)
    comm2 (X := S) (Y := T) φ
  have h2 : (F.adj.homEquiv S T φ).hom =
      ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension P)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ) ≫
      comm2.hom.app T := by
    have h1' : (F.adj.homEquiv S T φ).hom =
        (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension P)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫
        (Presheaf.restrictedULiftYoneda.{u + 1} P).map (𝟙 _) ≫
        (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T :=
      congrArg InducedCategory.Hom.hom h1
    refine h1'.trans ?_
    have hstep :
        (Presheaf.restrictedULiftYoneda.{u + 1} P).map
            (𝟙 ((uliftYoneda.{u + 1}.leftKanExtension P).obj S.obj)) ≫
          (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T =
        (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T :=
      (congrArg (· ≫ ((Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T))
        (CategoryTheory.Functor.map_id (Presheaf.restrictedULiftYoneda.{u + 1} P)
          ((uliftYoneda.{u + 1}.leftKanExtension P).obj S.obj))).trans (Category.id_comp _)
    have hu :
        ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension P)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ) =
        (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension P)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫
          (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ :=
      Adjunction.homEquiv_unit _ _ _ _
    exact (congrArg
      ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension P)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫ ·) hstep).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ comm2.hom.app T) hu.symm))
  have hrf : ((F.adj.homEquiv S T φ).hom.app (op V) x : P.obj V ⟶ T) =
      (((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension P)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ).app (op V) x).down :=
    congrArg (fun m => m.app (op V) x) h2
  exact hrf.trans (congrArg ULift.down h0)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem etaleTwoCell_beta_hom_eval
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (γ : f₁ ≅ f₂)
    (B : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (ψ : (sectionPairFunctor f₁ hX hY).obj V ⟶ B)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f₂ V hX hY).obj (op W)) :
    ((((etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.beta.hom.app B).hom.app (op V) ψ).hom.app
        (op W)) s =
      ψ.hom.app (op W) ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ.symm⟩ := by
  let F₁ := inducedEtaleGeometricMorphism f₁ hX hY
  let F₂ := inducedEtaleGeometricMorphism f₂ hX hY
  let P₁ := sectionPairFunctor f₁ hX hY
  let P₂ := sectionPairFunctor f₂ hX hY
  let A := F₁.R.obj B
  let ψA : A.obj.obj (op V) := ψ
  let yψ : uliftYoneda.{u + 1}.obj V ⟶ A.obj := uliftYonedaEquiv.symm ψA
  obtain ⟨e, β, hβ, he⟩ := etaleRingedToposCoherence.2.2 hX hY γ
  have hα : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha =
      Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β) := by
    have hβ_eq : ∀ V' W' s', ((β.hom.app V').hom.app (op W')) s' =
        ⟨s'.1, s'.2 ≪≫ Bicategory.whiskerLeftIso W'.v γ⟩ := hβ
    apply Iso.ext; apply NatTrans.ext; funext S
    have hnat : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha = e.toGeometricIso.alpha := by
      rw [he]
      dsimp only [etaleRingedToposTwoCellIso, Sheaf.RingedToposMorphism.Iso.mk_toGeometricIso,
        Sheaf.RingedToposMorphism.geometricIsoFromInverseImage]
      congr 2
      apply Iso.ext; apply NatTrans.ext; funext V'
      ext W' s'
      cases W' with | op W' =>
      exact (hβ_eq V' W' s').symm
    exact congrArg (fun u => u.hom.app S) (hnat.trans he)
  have hc_def : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.beta.hom.app B =
      F₂.adj.homEquiv A B
        ((etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.inv.app A ≫
          F₁.adj.counit.app B) := by
    apply (F₂.adj.homEquiv A B).symm.injective
    rw [Equiv.symm_apply_apply]
    have hb := Sheaf.geometricIso_beta_eq_conjugate
      (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso
    rw [hb]
    exact conjugateEquiv_counit F₁.adj F₂.adj _ B
  have hmap_eq :
      (((etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.beta.hom.app B).hom.app (op V) ψ :
        P₂.obj V ⟶ B) = β.inv.app V ≫ ψ := by
    have h1 : (((etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.beta.hom.app B).hom.app
        (op V) ψA : P₂.obj V ⟶ B) =
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P₂).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P₂).map yψ ≫
            (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.inv.app A ≫
              F₁.adj.counit.app B :=
      (congrArg (fun m => (m.hom.app (op V) ψA : P₂.obj V ⟶ B)) hc_def).trans
        (etale_adj_homEquiv_app f₂ hX hY A B _ V ψA)
    have hαinv : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.inv.app A =
        (uliftYoneda.{u + 1}.lan.map β.inv).app A.obj := by
      rw [hα]; rfl
    have hnat_β :
        (uliftYoneda.{u + 1}.leftKanExtension P₂).map yψ ≫
          (uliftYoneda.{u + 1}.lan.map β.inv).app A.obj =
        (uliftYoneda.{u + 1}.lan.map β.inv).app (uliftYoneda.{u + 1}.obj V) ≫
          (uliftYoneda.{u + 1}.leftKanExtension P₁).map yψ :=
      (uliftYoneda.{u + 1}.lan.map β.inv).naturality yψ
    have hfac_β :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P₂).app V ≫
          (uliftYoneda.{u + 1}.lan.map β.inv).app (uliftYoneda.{u + 1}.obj V) =
        β.inv.app V ≫ (uliftYoneda.{u + 1}.leftKanExtensionUnit P₁).app V := by
      simp [P₁, P₂, Functor.lan]
    have hcounit_ψ :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P₁).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P₁).map yψ ≫ F₁.adj.counit.app B = ψ := by
      have hc1 : F₁.adj.homEquiv A B (F₁.adj.counit.app B) = 𝟙 A := by
        rw [Adjunction.homEquiv_unit]
        exact F₁.adj.right_triangle_components B
      exact (etale_adj_homEquiv_app f₁ hX hY A B (F₁.adj.counit.app B) V ψA).symm.trans
        (congrArg (fun m => m.hom.app (op V) ψA) hc1)
    rw [h1, hαinv, ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtension P₂).map yψ), hnat_β,
      Category.assoc, ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit P₂).app V),
      hfac_β, Category.assoc, hcounit_ψ]
  have hβ_inv : ((β.inv.app V).hom.app (op W)) s =
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ.symm⟩ := by
    let s' : (sectionPairPresheaf f₁ V hX hY).obj (op W) :=
      ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ.symm⟩
    have hfwd : ((β.hom.app V).hom.app (op W)) s' = s := by
      rw [hβ V W s']
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext; intro T
      apply Cat.Hom₂.ext; ext x
      have hinv : (γ.inv.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj x) ≫
          (γ.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj x) = 𝟙 _ :=
        congrArg (fun m => (m.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj x)) γ.inv_hom_id
      change ((s.2.hom.as.app T).toNatTrans.app x ≫
          (γ.inv.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj x)) ≫
          (γ.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj x) =
        (s.2.hom.as.app T).toNatTrans.app x
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))
    have hcomp : ((β.inv.app V).hom.app (op W)) (((β.hom.app V).hom.app (op W)) s') = s' :=
      congrArg (fun m => (m.hom.app (op W)) s') (β.hom_inv_id_app V)
    rw [hfwd] at hcomp
    exact hcomp
  exact (congrArg (fun m => (m.hom.app (op W)) s) hmap_eq).trans
    (congrArg (ψ.hom.app (op W)) hβ_inv)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem etaleCompIso_beta_hom_eval
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (B : Sheaf (etaleTopology Z.toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (ψ : (sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ B)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    ((((((etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta.hom.app B).hom.app
        (op V) ψ).hom.app (op U) s).hom.app (op W)) t) =
      ψ.hom.app (op W) (etaleCompositeSectionPair f g hX hY hZ V U W s t) := by
  let F := inducedEtaleGeometricMorphism f hX hY
  let G := inducedEtaleGeometricMorphism g hY hZ
  let H := inducedEtaleGeometricMorphism (g.vcomp f) hX hZ
  let P := sectionPairFunctor f hX hY
  let Q := sectionPairFunctor (g.vcomp f) hX hZ
  let β : P ⋙ G.L ≅ Q := NatIso.ofComponents
    (fun V' => haveI := (etaleCompositionSectionPairLaws f g hX hY hZ).2 V'
      asIso (etaleCompositionOnRepresentable f g hX hY hZ V'))
    (fun a => (etaleCompositionSectionPairLaws f g hX hY hZ).1 a)
  let : G.L.IsLeftAdjoint := G.adj.isLeftAdjoint
  let e := (G.L.lanCompIsoOfPreserves uliftYoneda.{u + 1}).app P
  let A := H.R.obj B
  let ψA : A.obj.obj (op V) := ψ
  let yψ : uliftYoneda.{u + 1}.obj V ⟶ A.obj := uliftYonedaEquiv.symm ψA
  let cIso := (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta
  let α := etaleCompositionGeometricInverseImageIso f g hX hY hZ
  have hc_def : cIso.hom.app B =
      (F.adj.comp G.adj).homEquiv A B (α.inv.app A ≫ H.adj.counit.app B) := by
    apply ((F.adj.comp G.adj).homEquiv A B).symm.injective
    have hβ := Sheaf.geometricIso_beta_eq_conjugate
      (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso
    rw [etaleRingedToposCompositionIso_toGeometricIso_alpha] at hβ
    dsimp only [cIso]
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, hβ]
    exact conjugateEquiv_counit H.adj (F.adj.comp G.adj) α.inv B
  have hstep1 :
      ((cIso.hom.app B).hom.app (op V) ψA : P.obj V ⟶ G.R.obj B) =
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map yψ ≫
          G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B) := by
    have h1 := congrArg (fun m => (m.hom.app (op V) ψA : P.obj V ⟶ G.R.obj B))
      (hc_def.trans (by rw [Adjunction.comp_homEquiv]))
    exact h1.trans (etale_adj_homEquiv_app f hX hY A (G.R.obj B)
      (G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B)) V ψA)
  have hpull :
      (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
        (uliftYoneda.{u + 1}.leftKanExtension P).map yψ ≫
        G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B) =
      G.adj.homEquiv (P.obj V) B
        (G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
          G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
          α.inv.app A ≫ H.adj.counit.app B) := by
    have h2 := (G.adj.homEquiv_naturality_left
      ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ :
        (uliftYoneda.{u + 1}.leftKanExtension P).obj (uliftYoneda.{u + 1}.obj V) ⟶ F.L.obj A)
      (α.inv.app A ≫ H.adj.counit.app B)).symm
    have h1 := (G.adj.homEquiv_naturality_left
      ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V)
      (G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
        α.inv.app A ≫ H.adj.counit.app B)).symm
    exact (congrArg ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫ ·) h2).trans h1
  have hgoal_eq :
      G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
        G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
        α.inv.app A ≫ H.adj.counit.app B =
      etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ := by
    have hαinv : α.inv.app A = e.hom.app A.obj ≫ (uliftYoneda.{u + 1}.lan.map β.hom).app A.obj :=
      Category.id_comp _
    have hnat_e :
        G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫ e.hom.app A.obj =
          e.hom.app (uliftYoneda.{u + 1}.obj V) ≫
            (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ :=
      e.hom.naturality yψ
    have hnat_β :
        (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ ≫
            (uliftYoneda.{u + 1}.lan.map β.hom).app A.obj =
          (uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V) ≫
            (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ :=
      (uliftYoneda.{u + 1}.lan.map β.hom).naturality yψ
    have hfac_e :
        G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
            e.hom.app (uliftYoneda.{u + 1}.obj V) =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V :=
      Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app G.L P uliftYoneda.{u + 1} V
    have hfac_β :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V ≫
          (uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V) =
        β.hom.app V ≫ (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V := by
      simp [Functor.lan]
    have hcounit_ψ :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ H.adj.counit.app B = ψ := by
      have hc1 : H.adj.homEquiv A B (H.adj.counit.app B) = 𝟙 A := by
        rw [Adjunction.homEquiv_unit]
        exact H.adj.right_triangle_components B
      exact (etale_adj_homEquiv_app (g.vcomp f) hX hZ A B (H.adj.counit.app B) V ψA).symm.trans
        (congrArg (fun m => m.hom.app (op V) ψA) hc1)
    rw [hαinv]
    calc
      G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
          G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
          (e.hom.app A.obj ≫ (uliftYoneda.{u + 1}.lan.map β.hom).app A.obj) ≫ H.adj.counit.app B
          = (G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
              e.hom.app (uliftYoneda.{u + 1}.obj V)) ≫
            ((uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ ≫
              (uliftYoneda.{u + 1}.lan.map β.hom).app A.obj) ≫ H.adj.counit.app B := by
        rw [Category.assoc (e.hom.app A.obj),
          ← Category.assoc (G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ)), hnat_e]
        simp only [Category.assoc]
      _ = ((uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V ≫
              (uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V)) ≫
            (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ H.adj.counit.app B := by
        rw [hfac_e, hnat_β, Category.assoc ((uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V)),
          ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V)]
      _ = β.hom.app V ≫
            ((uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V ≫
              (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ H.adj.counit.app B) := by
        rw [hfac_β, Category.assoc]
      _ = etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ := by
        rw [hcounit_ψ]; rfl
  have hconj : ((cIso.hom.app B).hom.app (op V) ψ : P.obj V ⟶ G.R.obj B) =
      G.adj.homEquiv (P.obj V) B (etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ) :=
    (hstep1.trans hpull).trans (congrArg (G.adj.homEquiv (P.obj V) B) hgoal_eq)
  have hrep : ((G.adj.homEquiv (P.obj V) (Q.obj V)
      (etaleCompositionOnRepresentable f g hX hY hZ V)).hom.app (op U) s :
      (sectionPairFunctor g hY hZ).obj U ⟶ Q.obj V) =
      etaleComposeOnSectionPair f g hX hY hZ V U s := by
    let Q₀ := sectionPairFunctor g hY hZ
    let adj0 := Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
      (uliftYoneda.{u + 1}.leftKanExtensionUnit Q₀)
    have h0 := etale_adj_homEquiv_app g hY hZ (P.obj V) (Q.obj V)
      (etaleCompositionOnRepresentable f g hX hY hZ V) U s
    have h0' := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
      (L := uliftYoneda.{u + 1}.leftKanExtension Q₀)
      (uliftYoneda.{u + 1}.leftKanExtensionUnit Q₀) (P := (P.obj V).obj) (Y := Q.obj V)
      (etaleCompositionOnRepresentable f g hX hY hZ V) (Z := op U) s
    have hsymm : (adj0.homEquiv (P.obj V).obj (Q.obj V)
        (etaleCompositionOnRepresentable f g hX hY hZ V)).app (op U) s =
        ULift.up (etaleComposeOnSectionPair f g hX hY hZ V U s) := by
      change (adj0.homEquiv _ _ ((adj0.homEquiv _ _).symm _)).app (op U) s = _
      erw [Equiv.apply_symm_apply]
      rfl
    exact h0.trans ((congrArg ULift.down h0').symm.trans (congrArg ULift.down hsymm))
  have hevalU :
      (((cIso.hom.app B).hom.app (op V) ψ).hom.app (op U) s :
        (sectionPairFunctor g hY hZ).obj U ⟶ B) =
      etaleComposeOnSectionPair f g hX hY hZ V U s ≫ ψ := by
    have h1 := congrArg (fun m => (m.hom.app (op U) s : (sectionPairFunctor g hY hZ).obj U ⟶ B)) hconj
    refine h1.trans ?_
    rw [G.adj.homEquiv_naturality_right]
    change (((G.adj.homEquiv (P.obj V) (Q.obj V)
      (etaleCompositionOnRepresentable f g hX hY hZ V)).hom.app (op U) s) ≫ ψ) = _
    rw [hrep]
  exact congrArg (fun m => (m.hom.app (op W)) t) hevalU

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Associativity (pentagon) law for the étale ringed-topos comparisons of Deligne–Mumford
stacks. For composable `W → Z → Y → X`, write `F, G, H` for the induced morphisms of small étale
ringed topoi. There are invertible ring-compatible 2-morphisms `e₁ : F_{gf} ⋙ H ≅ (F ⋙ G) ⋙ H`
and `e₂ : F ⋙ G_{hg} ≅ F ⋙ (G ⋙ H)` whose inverse-image parts are the whiskerings of the
inverse-image parts of the composition comparisons for `(f, g)` and `(g, h)`, such that the
comparison for the associator 2-cell, then the composition comparison for `(g ∘ f, h)`, then
`e₁`, then the ringed associator, equals the composition comparison for `(f, h ∘ g)` followed
by `e₂`. -/
@[blueprint "etale_ringed_topos_composition_pentagon"]
theorem etaleRingedToposComposition_pentagon
    {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (h : StackInGroupoids.Hom W Z) :
    ∃ (e₁ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).comp
          (inducedEtaleRingedToposMorphism h hZ hW))
        (((inducedEtaleRingedToposMorphism f hX hY).comp
          (inducedEtaleRingedToposMorphism g hY hZ)).comp
          (inducedEtaleRingedToposMorphism h hZ hW)))
      (e₂ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hX hY).comp
          (inducedEtaleRingedToposMorphism (h.vcomp g) hY hW))
        ((inducedEtaleRingedToposMorphism f hX hY).comp
          ((inducedEtaleRingedToposMorphism g hY hZ).comp
            (inducedEtaleRingedToposMorphism h hZ hW)))),
      e₁.toGeometricIso.alpha =
          Functor.isoWhiskerRight (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.alpha
            (inducedEtaleRingedToposMorphism h hZ hW).geometric.L ∧
        e₂.toGeometricIso.alpha =
          Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism f hX hY).geometric.L
            (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.alpha ∧
        (etaleRingedToposTwoCellIso hX hW (Pseudofunctor.StrongTrans.associator h g f)).trans
            ((etaleRingedToposCompositionIso (g.vcomp f) h hX hZ hW).trans
              (e₁.trans (Sheaf.RingedToposMorphism.associator _ _ _))) =
          (etaleRingedToposCompositionIso f (h.vcomp g) hX hY hW).trans e₂ := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G := inducedEtaleRingedToposMorphism g hY hZ
  let H := inducedEtaleRingedToposMorphism h hZ hW
  let Fgf := inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ
  let Ghg := inducedEtaleRingedToposMorphism (h.vcomp g) hY hW
  obtain ⟨e₁, he₁, _⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 Fgf (F.comp G) H H).1
    (etaleRingedToposCompositionIso f g hX hY hZ)
  obtain ⟨e₂, he₂, _⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 F F Ghg (G.comp H)).2
    (etaleRingedToposCompositionIso g h hY hZ hW)
  refine ⟨e₁, e₂, he₁, he₂, ?_⟩
  have he₁_beta : e₁.toGeometricIso.beta =
      Functor.isoWhiskerLeft H.geometric.R
        (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta := by
    have hsymm : e₁.toGeometricIso.beta.symm =
        (Functor.isoWhiskerLeft H.geometric.R
          (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta).symm := by
      apply Iso.ext
      rw [Sheaf.geometricIso_beta_eq_conjugate e₁.toGeometricIso,
        Sheaf.geometricIso_beta_eq_conjugate (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso]
      change conjugateEquiv ((F.comp G).geometric.adj.comp H.geometric.adj)
          (Fgf.geometric.adj.comp H.geometric.adj) e₁.toGeometricIso.alpha.hom =
        Functor.whiskerLeft H.geometric.R
          (conjugateEquiv (F.comp G).geometric.adj Fgf.geometric.adj
            (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.alpha.hom)
      rw [he₁]
      exact conjugateEquiv_whiskerRight (F.comp G).geometric.adj Fgf.geometric.adj H.geometric.adj _
    simpa only [Iso.symm_symm_eq] using congrArg Iso.symm hsymm
  have he₂_beta : e₂.toGeometricIso.beta =
      Functor.isoWhiskerRight
        (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.beta F.geometric.R := by
    have hsymm : e₂.toGeometricIso.beta.symm =
        (Functor.isoWhiskerRight
          (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.beta F.geometric.R).symm := by
      apply Iso.ext
      rw [Sheaf.geometricIso_beta_eq_conjugate e₂.toGeometricIso,
        Sheaf.geometricIso_beta_eq_conjugate (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso]
      change conjugateEquiv (F.geometric.adj.comp (G.comp H).geometric.adj)
          (F.geometric.adj.comp Ghg.geometric.adj) e₂.toGeometricIso.alpha.hom =
        Functor.whiskerRight
          (conjugateEquiv (G.comp H).geometric.adj Ghg.geometric.adj
            (etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.alpha.hom) F.geometric.R
      rw [he₂]
      exact conjugateEquiv_whiskerLeft (G.comp H).geometric.adj Ghg.geometric.adj F.geometric.adj _
    simpa only [Iso.symm_symm_eq] using congrArg Iso.symm hsymm
  have hassoc_beta : ∀ B,
      (Sheaf.RingedToposMorphism.associator
        (inducedEtaleRingedToposMorphism f hX hY)
        (inducedEtaleRingedToposMorphism g hY hZ)
        (inducedEtaleRingedToposMorphism h hZ hW)).toGeometricIso.beta.hom.app B = 𝟙 _ := by
    have hgen : ∀ {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
        [Category.{u + 1} C₃] [Category.{u + 1} C₄]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
        (M₁ : Sheaf.RingedToposMorphism R₁ R₂) (M₂ : Sheaf.RingedToposMorphism R₂ R₃)
        (M₃ : Sheaf.RingedToposMorphism R₃ R₄) (B : Sheaf J₄ (Type (u + 1))),
        (Sheaf.RingedToposMorphism.associator M₁ M₂ M₃).toGeometricIso.beta.hom.app B = 𝟙 _ := by
      intro C₁ C₂ C₃ C₄ _ _ _ _ J₁ J₂ J₃ J₄ R₁ R₂ R₃ R₄ M₁ M₂ M₃ B
      have hinv : (Sheaf.RingedToposMorphism.associator M₁ M₂ M₃).toGeometricIso.beta.inv.app B =
          𝟙 _ := Sheaf.ringedAssociator_beta_inv_app M₁ M₂ M₃ B
      have hcomp := (Sheaf.RingedToposMorphism.associator M₁ M₂ M₃).toGeometricIso.beta.inv_hom_id_app B
      change (Sheaf.RingedToposMorphism.associator M₁ M₂ M₃).toGeometricIso.beta.inv.app B ≫
        (Sheaf.RingedToposMorphism.associator M₁ M₂ M₃).toGeometricIso.beta.hom.app B = 𝟙 _ at hcomp
      rw [hinv, Category.id_comp] at hcomp
      exact hcomp
    exact hgen (inducedEtaleRingedToposMorphism f hX hY)
      (inducedEtaleRingedToposMorphism g hY hZ)
      (inducedEtaleRingedToposMorphism h hZ hW)
  apply ringedIso_eq_of_beta_hom
  intro B
  rw [ringedIso_trans_beta, ringedIso_trans_beta, ringedIso_trans_beta, ringedIso_trans_beta]
  simp only [Iso.trans_hom, NatTrans.comp_app, he₁_beta, he₂_beta,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, hassoc_beta, Category.comp_id]
  apply ObjectProperty.hom_ext
  ext V ψ
  cases V with | op V =>
  apply ObjectProperty.hom_ext
  ext U s
  cases U with | op U =>
  apply ObjectProperty.hom_ext
  ext T t
  cases T with | op T =>
  apply ObjectProperty.hom_ext
  ext S u
  cases S with | op S =>
  let ψ₁ : (sectionPairFunctor (h.vcomp (g.vcomp f)) hX hW).obj V ⟶ B :=
    ((etaleRingedToposTwoCellIso hX hW (Pseudofunctor.StrongTrans.associator h g f)).toGeometricIso.beta.hom.app B).hom.app (op V) ψ
  have hLHS :
      (((((((etaleRingedToposTwoCellIso hX hW (Pseudofunctor.StrongTrans.associator h g f)).toGeometricIso.beta.hom.app B ≫
          (etaleRingedToposCompositionIso (g.vcomp f) h hX hZ hW).toGeometricIso.beta.hom.app B ≫
          (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta.hom.app
            (H.geometric.R.obj B)).hom.app (op V) ψ).hom.app (op U) s).hom.app (op T) t).hom.app
        (op S)) u) =
      ψ.hom.app (op S)
        ⟨(etaleCompositeSectionPair (g.vcomp f) h hX hZ hW V T S
            (etaleCompositeSectionPair f g hX hY hZ V U T s t) u).1,
          (etaleCompositeSectionPair (g.vcomp f) h hX hZ hW V T S
            (etaleCompositeSectionPair f g hX hY hZ V U T s t) u).2 ≪≫
            Bicategory.whiskerLeftIso S.v (Pseudofunctor.StrongTrans.associator h g f).symm⟩ := by
    let ψ₂ : (sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ H.geometric.R.obj B :=
      ((etaleRingedToposCompositionIso (g.vcomp f) h hX hZ hW).toGeometricIso.beta.hom.app B).hom.app (op V) ψ₁
    have h1 := etaleCompIso_beta_hom_eval f g hX hY hZ (H.geometric.R.obj B) V ψ₂ U s T t
    have h2 := etaleCompIso_beta_hom_eval (g.vcomp f) h hX hZ hW B V ψ₁ T
      (etaleCompositeSectionPair f g hX hY hZ V U T s t) S u
    have h3 := etaleTwoCell_beta_hom_eval hX hW (Pseudofunctor.StrongTrans.associator h g f) B V ψ S
      (etaleCompositeSectionPair (g.vcomp f) h hX hZ hW V T S
        (etaleCompositeSectionPair f g hX hY hZ V U T s t) u)
    change (((((etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta.hom.app
        (H.geometric.R.obj B)).hom.app (op V) ψ₂).hom.app (op U) s).hom.app (op T) t).hom.app (op S) u = _
    rw [h1]
    exact h2.trans h3
  have hRHS :
      ((((((etaleRingedToposCompositionIso f (h.vcomp g) hX hY hW).toGeometricIso.beta.hom.app B ≫
          F.geometric.R.map
            ((etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.beta.hom.app B)).hom.app
        (op V) ψ).hom.app (op U) s).hom.app (op T) t).hom.app (op S)) u =
      ψ.hom.app (op S)
        (etaleCompositeSectionPair f (h.vcomp g) hX hY hW V U S s
          (etaleCompositeSectionPair g h hY hZ hW U T S t u)) := by
    let ψ₀ : (sectionPairFunctor f hX hY).obj V ⟶ Ghg.geometric.R.obj B :=
      ((etaleRingedToposCompositionIso f (h.vcomp g) hX hY hW).toGeometricIso.beta.hom.app B).hom.app (op V) ψ
    have h1 := etaleCompIso_beta_hom_eval g h hY hZ hW B U (ψ₀.hom.app (op U) s) T t S u
    have h2 := etaleCompIso_beta_hom_eval f (h.vcomp g) hX hY hW B V ψ U s S
      (etaleCompositeSectionPair g h hY hZ hW U T S t u)
    change (((((etaleRingedToposCompositionIso g h hY hZ hW).toGeometricIso.beta.hom.app B).hom.app
        (op U) (ψ₀.hom.app (op U) s)).hom.app (op T) t).hom.app (op S)) u = _
    exact h1.trans h2
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  apply congrArg (ψ.hom.app (op S))
  refine Sigma.ext (Category.assoc u.1 t.1 s.1).symm (heq_of_eq ?_)
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Q
  apply Cat.Hom₂.ext
  ext x
  rcases x with ⟨⟨x⟩⟩
  have hpair_app : ∀ {X₁ X₂ X₃ : StackInGroupoids.{u}}
      (f₁ : StackInGroupoids.Hom X₂ X₁) (f₂ : StackInGroupoids.Hom X₃ X₂)
      (hX₁ : IsDeligneMumford X₁) (hX₂ : IsDeligneMumford X₂) (hX₃ : IsDeligneMumford X₃)
      (V₁ : AlgebraicSpaceEtaleObject X₁.toSchPseudofunctor)
      (V₂ : AlgebraicSpaceEtaleObject X₂.toSchPseudofunctor)
      (V₃ : AlgebraicSpaceEtaleObject X₃.toSchPseudofunctor)
      (a : (sectionPairPresheaf f₁ V₁ hX₁ hX₂).obj (op V₂))
      (b : (sectionPairPresheaf f₂ V₂ hX₂ hX₃).obj (op V₃))
      (y : (ofAlgSpace V₃.V).toSchPseudofunctor.obj Q),
      ((etaleCompositeSectionPair f₁ f₂ hX₁ hX₂ hX₃ V₁ V₂ V₃ a b).2.hom.as.app Q).toNatTrans.app y =
        (a.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (b.1.hom.app Q.as y.down.as))) ≫
          (f₁.app Q).toFunctor.map ((b.2.hom.as.app Q).toNatTrans.app y) := by
    intro X₁ X₂ X₃ f₁ f₂ hX₁ hX₂ hX₃ V₁ V₂ V₃ a b y
    rcases y with ⟨⟨y⟩⟩
    change (V₁.v.app Q).toFunctor.map (𝟙 _) ≫
        (𝟙 _ ≫ ((a.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (b.1.hom.app Q.as y))) ≫
        (𝟙 _ ≫ ((f₁.app Q).toFunctor.map ((b.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk y))) ≫
        𝟙 _)))) = _
    rw [(V₁.v.app Q).toFunctor.map_id]
    simp only [Category.id_comp, Category.comp_id]
  change ((etaleCompositeSectionPair (g.vcomp f) h hX hZ hW V T S
      (etaleCompositeSectionPair f g hX hY hZ V U T s t) u).2.hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk x)) ≫ 𝟙 _ =
    ((etaleCompositeSectionPair f (h.vcomp g) hX hY hW V U S s
      (etaleCompositeSectionPair g h hY hZ hW U T S t u)).2.hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk x))
  rw [Category.comp_id, hpair_app, hpair_app, hpair_app, hpair_app, Functor.map_comp,
    Category.assoc]
  rfl

end HodgeAtoms.Stack
