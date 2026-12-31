module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}}

private theorem mapId_inv_mapComp_inv_heq
    {P : SchPseudofunctor.{u}}
    {X Z : LocallyDiscrete Scheme.{u}ᵒᵖ} (b : X ⟶ Z) (y : P.obj X) :
    HEq (𝟙 ((P.map b).toFunctor.obj y))
      ((P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
        (P.mapComp (𝟙 X) b).inv.toNatTrans.app y) := by
  have hlu := P.map₂_left_unitor_app b y
  have h1 : (P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
      (P.mapComp (𝟙 X) b).inv.toNatTrans.app y =
      (P.map₂ (λ_ b).inv).toNatTrans.app y := by
    have hm1 : (P.mapId X).hom.toNatTrans.app y ≫ (P.mapId X).inv.toNatTrans.app y = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]; rfl
    have hm2 : (P.mapComp (𝟙 X) b).hom.toNatTrans.app y ≫
        (P.mapComp (𝟙 X) b).inv.toNatTrans.app y = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]; rfl
    have hlhs : (P.map₂ (λ_ b).hom).toNatTrans.app y ≫
        (P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
        (P.mapComp (𝟙 X) b).inv.toNatTrans.app y = 𝟙 _ := by
      rw [hlu, Category.assoc, ← Category.assoc ((P.map b).toFunctor.map _),
        ← Functor.map_comp, hm1, CategoryTheory.Functor.map_id]
      exact (congrArg _ (Category.id_comp _)).trans hm2
    have hlinv_hom : (P.map₂ (λ_ b).inv).toNatTrans.app y ≫
        (P.map₂ (λ_ b).hom).toNatTrans.app y = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, ← P.map₂_comp, Iso.inv_hom_id, P.map₂_id]; rfl
    calc (P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
          (P.mapComp (𝟙 X) b).inv.toNatTrans.app y
        = 𝟙 ((P.map b).toFunctor.obj y) ≫
          ((P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
            (P.mapComp (𝟙 X) b).inv.toNatTrans.app y) :=
          (Category.id_comp _).symm
      _ = ((P.map₂ (λ_ b).inv).toNatTrans.app y ≫ (P.map₂ (λ_ b).hom).toNatTrans.app y) ≫
          ((P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
            (P.mapComp (𝟙 X) b).inv.toNatTrans.app y) :=
          congrArg (· ≫ _) hlinv_hom.symm
      _ = (P.map₂ (λ_ b).inv).toNatTrans.app y ≫
          ((P.map₂ (λ_ b).hom).toNatTrans.app y ≫
            (P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
            (P.mapComp (𝟙 X) b).inv.toNatTrans.app y) := Category.assoc _ _ _
      _ = (P.map₂ (λ_ b).inv).toNatTrans.app y ≫ 𝟙 _ := congrArg (_ ≫ ·) hlhs
      _ = (P.map₂ (λ_ b).inv).toNatTrans.app y := Category.comp_id _
  have hlinv : (λ_ b).inv = eqToHom (Category.id_comp b).symm := Subsingleton.elim _ _
  have h2 := P.map₂_eqToHom b _ (Category.id_comp b).symm
  have heq : (P.map b).toFunctor.map ((P.mapId X).inv.toNatTrans.app y) ≫
      (P.mapComp (𝟙 X) b).inv.toNatTrans.app y =
      eqToHom (by rw [Category.id_comp]; rfl) :=
    h1.trans ((congrArg (fun η => (P.map₂ η).toNatTrans.app y) hlinv).trans
      ((congrArg (fun η => η.toNatTrans.app y) h2).trans (by simp)))
  rw [heq]
  have hid : ∀ {a b' : P.obj Z} (h : a = b'), HEq (𝟙 a) (eqToHom h) := by
    rintro _ _ rfl; rfl
  exact hid _

private theorem eq_leftUnitor_symm_trans_eqToIso
    {F P : SchPseudofunctor.{u}}
    (q : F ⟶ P) (g : F ⟶ F)
    (hg : g = Pseudofunctor.StrongTrans.id F)
    (e : q ≅ g.vcomp q)
    (he : ∀ (T : Scheme.{u}ᵒᵖ) (k : F.obj ⟨T⟩),
      HEq ((e.hom.as.app ⟨T⟩).toNatTrans.app k) (𝟙 ((q.app ⟨T⟩).toFunctor.obj k))) :
    e = (Pseudofunctor.StrongTrans.leftUnitor q).symm ≪≫
      eqToIso (congrArg (fun φ : Pseudofunctor.StrongTrans F F => φ.vcomp q) hg.symm) := by
  subst hg
  simp only [eqToIso_refl, Iso.trans_refl]
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro S
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext k
  exact eq_of_heq ((he S.as k).trans HEq.rfl)

/-- The point comparison 2-cell for an identity arrow in the co-Grothendieck test category
is the inverse left unitor followed by transport along the equality of `schemeStackMap (𝟙 x.base)`
with the identity strong transformation. -/
theorem projectiveBundlePointIso_id_eq (x : Y.toSchPseudofunctor.CoGrothendieck)
    (hg_id : schemeStackMap (𝟙 x.base) =
      Pseudofunctor.StrongTrans.id (schemeStack x.base).toSchPseudofunctor) :
    projectiveBundlePointIso (𝟙 x) =
      (Pseudofunctor.StrongTrans.leftUnitor (projectiveBundlePoint x)).symm ≪≫
        eqToIso (congrArg
          (fun φ : Pseudofunctor.StrongTrans (schemeStack x.base).toSchPseudofunctor
              (schemeStack x.base).toSchPseudofunctor =>
            φ.vcomp (projectiveBundlePoint x)) hg_id.symm) := by
  refine eq_leftUnitor_symm_trans_eqToIso
    (projectiveBundlePoint x) (schemeStackMap (𝟙 x.base)) hg_id
    (projectiveBundlePointIso (𝟙 x)) (fun T k => ?_)
  have hc := projectiveBundlePointIso_component (𝟙 x) T k
  dsimp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] at hc
  let b := (pt (yoneda.obj x.base) (T := T.unop) k).op.toLoc
  have hB : HEq (𝟙 ((Y.toSchPseudofunctor.map b).toFunctor.obj x.fiber))
      ((Y.toSchPseudofunctor.map b).toFunctor.map
          ((Y.toSchPseudofunctor.mapId { as := op x.base }).inv.toNatTrans.app x.fiber) ≫
        (Y.toSchPseudofunctor.mapComp (𝟙 x.base).op.toLoc b).inv.toNatTrans.app x.fiber) := by
    simpa only [op_id, Quiver.Hom.id_toLoc] using
      mapId_inv_mapComp_inv_heq (P := Y.toSchPseudofunctor) b x.fiber
  have hobj : ((projectiveBundlePoint x).app ⟨T⟩).toFunctor.obj k =
      (Y.toSchPseudofunctor.map b).toFunctor.obj x.fiber := rfl
  exact hc.trans (hB.symm.trans (by rw [hobj]))

/-- Functor-level module-pullback identity for a stack map `p` from a scheme stack and an
endomorphism `g` equal to the identity, transported along the inverse left unitor. -/
theorem projectiveBundleEtaleBaseChange_id_functor_iso
    (hY : IsDeligneMumford Y)
    (X : Scheme.{u})
    (p : (schemeStack X).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (hg : g = Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor)
    (ptIso : p ≅ g.vcomp p)
    (hpt' : ptIso = (Pseudofunctor.StrongTrans.leftUnitor p).symm ≪≫
      eqToIso (congrArg
        (fun φ : Pseudofunctor.StrongTrans (schemeStack X).toSchPseudofunctor
            (schemeStack X).toSchPseudofunctor =>
          φ.vcomp p) hg.symm)) :
    (Sheaf.modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford X) ptIso).trans
          (etaleRingedToposCompositionIso p g hY (schemeStack_isDeligneMumford X)
            (schemeStack_isDeligneMumford X))) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism p hY (schemeStack_isDeligneMumford X))
        (inducedEtaleRingedToposMorphism g (schemeStack_isDeligneMumford X)
          (schemeStack_isDeligneMumford X))) =
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism p hY (schemeStack_isDeligneMumford X)))
        (Sheaf.modulePullbackIdIso
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor)).symm ≪≫
      Functor.isoWhiskerLeft
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism p hY (schemeStack_isDeligneMumford X)))
        (Sheaf.modulePullbackTwoIso.{u + 1}
          ((etaleRingedToposTwoCellIso (schemeStack_isDeligneMumford X)
              (schemeStack_isDeligneMumford X) (eqToIso hg)).trans
            (etaleRingedToposIdentityIso (schemeStack X)
              (schemeStack_isDeligneMumford X)))).symm := by
  let hX := schemeStack_isDeligneMumford X
  let A := inducedEtaleRingedToposMorphism p hY hX
  let IYet := inducedEtaleRingedToposMorphism
    (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) hX hX
  let IX := Sheaf.RingedToposMorphism.id
    (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
  subst hg
  subst hpt'
  have hrefl : ∀ {Z W : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
      (hW : IsDeligneMumford W) (f : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor),
      etaleRingedToposTwoCellIso hZ hW (Iso.refl f) =
        Sheaf.RingedToposMorphism.Iso.refl (inducedEtaleRingedToposMorphism f hZ hW) := by
    intro Z W hZ hW f
    apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
    have h := etaleRingedToposTwoCellIso_eqToIso_alpha hZ hW (rfl : f = f)
    have hr := Sheaf.RingedToposMorphism.Iso.eq_transport_alpha
      (rfl : inducedEtaleRingedToposMorphism f hZ hW = inducedEtaleRingedToposMorphism f hZ hW)
    simp only [eqToIso_refl] at h hr
    exact h.trans hr.symm
  have hid_eq : ((etaleRingedToposTwoCellIso hX hX
        (eqToIso (rfl : Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor =
          Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor))).trans
      (etaleRingedToposIdentityIso (schemeStack X) hX)) =
      etaleRingedToposIdentityIso (schemeStack X) hX := by
    apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [Sheaf.RingedToposMorphism.Iso.trans_alpha, etaleRingedToposTwoCellIso_eqToIso_alpha]
    simp
  obtain ⟨c, hc_alpha, htri⟩ := etaleRingedTopos_leftUnit hY hX p
  obtain ⟨e₂, he₂_alpha, he₂_coh⟩ := (Sheaf.modulePullback_coherence.2.2.2.2 A A IYet IX).2
    (etaleRingedToposIdentityIso (schemeStack X) hX)
  have hce : c = e₂ := Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq c e₂
    (hc_alpha.trans he₂_alpha.symm)
  rw [hce] at htri
  have hlu_symm : Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p).symm) =
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p))).symm := by
    apply Iso.ext
    apply (cancel_mono (Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p))).hom).mp
    simp only [Iso.symm_hom, Iso.inv_hom_id]
    have h1 := (Sheaf.modulePullback_coherence.2.1
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p).symm)
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p))).symm
    have h2 := etaleRingedToposTwoCellIso_trans hY hX
      (Pseudofunctor.StrongTrans.leftUnitor p).symm
      (Pseudofunctor.StrongTrans.leftUnitor p)
    rw [Iso.symm_self_id, hrefl] at h2
    have h3 := Sheaf.modulePullback_coherence.1 (inducedEtaleRingedToposMorphism p hY hX)
    exact congrArg Iso.hom
      ((h1.trans (congrArg Sheaf.modulePullbackTwoIso.{u + 1} h2.symm)).trans h3)
  have hru := (Sheaf.modulePullback_coherence.2.2.2.1 A).2
  have htri_mp : Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p)) =
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso p (𝟙 (schemeStack X).toSchPseudofunctor) hY hX hX) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1} e₂ ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.rightUnitor A) := by
    have ht0 : Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hY hX
          (Bicategory.leftUnitor (a := (schemeStack X).toSchPseudofunctor)
            (b := Y.toSchPseudofunctor) p)) =
        Sheaf.modulePullbackTwoIso.{u + 1}
          ((etaleRingedToposCompositionIso p (𝟙 (schemeStack X).toSchPseudofunctor) hY hX hX).trans
            (e₂.trans (Sheaf.RingedToposMorphism.rightUnitor A))) :=
      congrArg Sheaf.modulePullbackTwoIso.{u + 1} htri
    have ht1 := Sheaf.modulePullback_coherence.2.1
      (etaleRingedToposCompositionIso p (𝟙 (schemeStack X).toSchPseudofunctor) hY hX hX)
      (e₂.trans (Sheaf.RingedToposMorphism.rightUnitor A))
    have ht2 := Sheaf.modulePullback_coherence.2.1
      e₂ (Sheaf.RingedToposMorphism.rightUnitor A)
    exact ht0.trans (ht1.trans (congrArg _ ht2))
  have htri_inv : Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p).symm) =
      (Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.rightUnitor A)).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{u + 1} e₂).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso p (𝟙 (schemeStack X).toSchPseudofunctor) hY hX hX)).symm := by
    rw [hlu_symm, htri_mp, Iso.trans_symm, Iso.trans_symm, Iso.trans_assoc]
  have hleft_eq : (Pseudofunctor.StrongTrans.leftUnitor p).symm ≪≫
      eqToIso (congrArg
        (fun φ : Pseudofunctor.StrongTrans (schemeStack X).toSchPseudofunctor
            (schemeStack X).toSchPseudofunctor =>
          φ.vcomp p) (rfl : Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor =
            Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor)) =
      (Pseudofunctor.StrongTrans.leftUnitor p).symm := by
    simp
  have hpair_mp := Sheaf.modulePullback_coherence.2.1
    (etaleRingedToposTwoCellIso hY hX (Pseudofunctor.StrongTrans.leftUnitor p).symm)
    (etaleRingedToposCompositionIso p
      (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) hY hX hX)
  have hcomp_id : etaleRingedToposCompositionIso p
      (𝟙 (schemeStack X).toSchPseudofunctor) hY hX hX =
      etaleRingedToposCompositionIso p
        (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) hY hX hX := rfl
  rw [hid_eq, hleft_eq, hpair_mp, htri_inv, hcomp_id]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  have hru_inv := congrArg Iso.inv hru
  have he₂_inv := congrArg Iso.inv he₂_coh
  simp only [Iso.trans_inv, Functor.isoWhiskerLeft_inv, CategoryTheory.Category.assoc]
    at hru_inv he₂_inv ⊢
  rw [← hru_inv, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
  rw [← CategoryTheory.Category.assoc
    (Sheaf.modulePullbackCompIso A IX).inv (Sheaf.modulePullbackTwoIso e₂).inv
    (Sheaf.modulePullbackCompIso A IYet).hom, he₂_inv]
  simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id,
    CategoryTheory.Category.comp_id, Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  rfl

end HodgeAtoms.Stack
