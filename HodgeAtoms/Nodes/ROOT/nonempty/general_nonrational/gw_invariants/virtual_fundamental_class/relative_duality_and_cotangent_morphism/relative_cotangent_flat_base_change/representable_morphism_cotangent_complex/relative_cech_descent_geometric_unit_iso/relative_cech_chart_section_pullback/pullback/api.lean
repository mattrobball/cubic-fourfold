module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_second_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Pullback of a germ along a space map at a specified 2-cell is the germ at
the pasted, transported section pair. -/
theorem rcspbPB_germ {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (α : ofPresheafHom h.hom ≫ v ≅ v')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (s : (sectionPairPresheaf v V hX (algebraicSpace_isDeligneMumford A)).obj
      (op (identityChart A)))
    (x : F.obj.obj (op V)) :
    rcspbPB hX h α F (rcspbGerm v hX (algebraicSpace_isDeligneMumford A) s x) =
      rcspbGerm v' hX (algebraicSpace_isDeligneMumford A')
        (rcspbPastedPair hX h α s) x := by
  have hcomp := @rcspbGerm_comp X (ofAlgSpace A) (ofAlgSpace A') hX
    (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
    v (ofPresheafHom h.hom) V (identityChart A) (identityChart A') s
    (rcspbSpPair h) F x
  have htwo := @rcspbGerm_twoCell X (ofAlgSpace A') hX
    (algebraicSpace_isDeligneMumford A') (ofPresheafHom h.hom ≫ v) v' α V
    (identityChart A')
    (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') v
      (ofPresheafHom h.hom) hX (algebraicSpace_isDeligneMumford A)
      (algebraicSpace_isDeligneMumford A') V (identityChart A)
      (identityChart A') s (rcspbSpPair h)) F x
  simp only [rcspbPB, rcspbPastedPair]
  rw [← hcomp]
  exact htwo

/-- The two-cell inverse-image isomorphism respects vertical composition. -/
theorem rcspbTwoCellIso_trans {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {f g k : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (a : f ≅ g) (b : g ≅ k) :
    rcspbTwoCellIso hX hX' (a ≪≫ b) =
      rcspbTwoCellIso hX hX' a ≪≫ rcspbTwoCellIso hX hX' b := by
  show (etaleRingedToposTwoCellIso hX hX' (a ≪≫ b)).toGeometricIso.alpha =
    (etaleRingedToposTwoCellIso hX hX' a).toGeometricIso.alpha ≪≫
      (etaleRingedToposTwoCellIso hX hX' b).toGeometricIso.alpha
  simp only [etaleRingedToposTwoCellIso_trans,
    Sheaf.RingedToposMorphism.Iso.trans_alpha]

/-- The two-cell inverse-image isomorphism respects symmetry. -/
theorem rcspbTwoCellIso_symm {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {f g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (a : f ≅ g) :
    rcspbTwoCellIso hX hX' a.symm = (rcspbTwoCellIso hX hX' a).symm := by
  show (etaleRingedToposTwoCellIso hX hX' a.symm).toGeometricIso.alpha =
    (etaleRingedToposTwoCellIso hX hX' a).toGeometricIso.alpha.symm
  simp only [etaleRingedToposTwoCellIso_symm_alpha]

/-- The two-cell inverse-image isomorphism of an identification is the
identification of inverse images. -/
theorem rcspbTwoCellIso_eqToIso {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {f g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (h : f = g) :
    rcspbTwoCellIso hX hX' (eqToIso h) =
      eqToIso (congrArg
        (fun φ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
          (inducedEtaleGeometricMorphism φ hX hX').L) h) := by
  show (etaleRingedToposTwoCellIso hX hX' (eqToIso h)).toGeometricIso.alpha = _
  rw [etaleRingedToposTwoCellIso_eqToIso_alpha]
  rfl

/-- Whiskering an invertible 2-cell and taking symmetry commute. -/
theorem rcspbWhiskerLeftIso_symm {B : Type*} [CategoryTheory.Bicategory B]
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (α : g ≅ h) :
    (Bicategory.whiskerLeftIso f α).symm = Bicategory.whiskerLeftIso f α.symm := by
  apply Iso.ext
  simp only [Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom]

/-- Left whiskering of invertible 2-cells respects vertical composition. -/
theorem rcspbWhiskerLeftIso_trans {A B C : SchPseudofunctor.{u}} (F : A ⟶ B)
    {g₁ g₂ g₃ : B ⟶ C} (η₁ : g₁ ≅ g₂) (η₂ : g₂ ≅ g₃) :
    Bicategory.whiskerLeftIso F (η₁ ≪≫ η₂) =
      Bicategory.whiskerLeftIso F η₁ ≪≫ Bicategory.whiskerLeftIso F η₂ := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp]

/-- Two isomorphisms of section-pair modifications are heterogeneously equal
when their components are. -/
theorem rcspbIso_heq_of_app {X X' : StackInGroupoids.{u}}
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {φ φ' : W.V ⟶ V.V} {g g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hφ : φ = φ') (hg : g = g')
    (a : ofPresheafHom φ.hom ≫ V.v ≅ W.v ≫ g)
    (b : ofPresheafHom φ'.hom ≫ V.v ≅ W.v ≫ g')
    (happ : ∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
      HEq ((a.hom.as.app T).toNatTrans.app x) ((b.hom.as.app T).toNatTrans.app x)) :
    HEq a b := by
  cases hφ
  cases hg
  apply heq_of_eq
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext x
  exact eq_of_heq (happ T x)

/-- Section pairs with equal underlying maps and heterogeneously equal
modifications are heterogeneously equal. -/
theorem rcspbPair_heq {X X' : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hX' : IsDeligneMumford X')
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {g g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (hg : g = g')
    (s : (sectionPairPresheaf g V hX hX').obj (op W))
    (s' : (sectionPairPresheaf g' V hX hX').obj (op W))
    (h1 : s.1 = s'.1) (h2 : HEq s.2 s'.2) : HEq s s' := by
  cases hg
  exact heq_of_eq (Sigma.ext h1 h2)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical section pair of a composite space map is heterogeneously
equal to the composite of the canonical section pairs. -/
theorem rcspbSpPair_comp_heq {A A' A'' : AlgSpace.{u}} (h : A' ⟶ A) (h' : A'' ⟶ A') :
    HEq (rcspbSpPair (h' ≫ h))
      (@etaleCompositeSectionPair (ofAlgSpace A) (ofAlgSpace A') (ofAlgSpace A'')
        (ofPresheafHom h.hom) (ofPresheafHom h'.hom)
        (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
        (algebraicSpace_isDeligneMumford A'') (identityChart A) (identityChart A')
        (identityChart A'') (rcspbSpPair h) (rcspbSpPair h')) := by
  have hfst : (rcspbSpPair (h' ≫ h)).1 =
      (@etaleCompositeSectionPair (ofAlgSpace A) (ofAlgSpace A') (ofAlgSpace A'')
        (ofPresheafHom h.hom) (ofPresheafHom h'.hom)
        (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
        (algebraicSpace_isDeligneMumford A'') (identityChart A) (identityChart A')
        (identityChart A'') (rcspbSpPair h) (rcspbSpPair h')).1 := by
    rw [etaleCompositeSectionPair_fst]
    simp only [rcspbSpPair]
    simp [CategoryTheory.Category.assoc]
  refine rcspbPair_heq (algebraicSpace_isDeligneMumford A)
    (algebraicSpace_isDeligneMumford A'') (ofPresheafHom_comp_algSpace h'.hom h.hom)
    _ _ hfst ?_
  refine rcspbIso_heq_of_app hfst (ofPresheafHom_comp_algSpace h'.hom h.hom) _ _ ?_
  intro T x
  simp only [rcspbSpPair, etaleCompositeSectionPair_snd_app]
  simp [eqToHom_map]
  apply Stacks.SheafOfModules.DifferentialGradedModule.eqToHom_heq_eqToHom
  · have hpres : (eqToHom (identityChart_underlying A'')).hom ≫ (h'.hom ≫ h.hom) ≫
        (eqToHom (identityChart_underlying A).symm).hom =
      ((eqToHom (identityChart_underlying A'')).hom ≫ h'.hom ≫
        (eqToHom (identityChart_underlying A').symm).hom) ≫
        ((eqToHom (identityChart_underlying A')).hom ≫ h.hom ≫
          (eqToHom (identityChart_underlying A).symm).hom) := by
      simp [CategoryTheory.Category.assoc]
    rw [hpres, ofPresheafHom_comp_algSpace]
    rfl
  · rfl

/-- Transport of a germ along an equality of stack morphisms. -/
theorem rcspbGerm_eqToIso_app {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {g g' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (he : g = g')
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (s : (sectionPairPresheaf g V hX hX').obj (op W))
    (s' : (sectionPairPresheaf g' V hX hX').obj (op W)) (hs : HEq s s')
    {G : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
    (x : G.obj.obj (op V)) :
    ((eqToIso (congrArg (fun φ => (inducedEtaleGeometricMorphism φ hX hX').L)
      he)).hom.app G).hom.app (op W) (rcspbGerm g hX hX' s x) =
      rcspbGerm g' hX hX' s' x := by
  cases he
  have hss : s = s' := eq_of_heq hs
  subst hss
  simp

/-- Conjugation of the composition comparison by an identification of the
second factor. -/
theorem rcspbCompIso_eqToIso {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {A'' : AlgSpace.{u}} (h : A' ⟶ A) (h' : A'' ⟶ A')
    (g : (ofAlgSpace A'').toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor)
    (he : g = (ofPresheafHom h'.hom).vcomp (ofPresheafHom h.hom)) :
    (rcspbCompIso hX (algebraicSpace_isDeligneMumford A)
      (algebraicSpace_isDeligneMumford A'') v g).symm ≪≫
      eqToIso (congrArg (fun φ => (inducedEtaleGeometricMorphism φ hX
        (algebraicSpace_isDeligneMumford A'')).L) (congrArg (· ≫ v) he)) =
    eqToIso (congrArg (fun φ => (inducedEtaleGeometricMorphism v hX
        (algebraicSpace_isDeligneMumford A)).L ⋙
      (inducedEtaleGeometricMorphism φ (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford A'')).L) he) ≪≫
      (rcspbCompIso hX (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford A'') v
        ((ofPresheafHom h'.hom).vcomp (ofPresheafHom h.hom))).symm := by
  cases he
  simp only [eqToIso_refl]
  exact (Iso.refl_trans _).symm

/-- Pure functor algebra for the composition pentagon. -/
private theorem rcspbPullAlg {C D E G : Type*} [Category C] [Category D] [Category E] [Category G]
    {Lf : C ⥤ D} {Lg : D ⥤ E} {Lk : E ⥤ G} {Lgf Lf' : C ⥤ E} {Lkg : D ⥤ G}
    {Lkgf Lkgf' Lkf' : C ⥤ G}
    (c1 : Lgf ≅ Lf ⋙ Lg) (c2 : Lkg ≅ Lg ⋙ Lk) (c3 : Lkgf ≅ Lgf ⋙ Lk)
    (c4 : Lkgf' ≅ Lf ⋙ Lkg) (c5 : Lkf' ≅ Lf' ⋙ Lk) (a : Lkgf' ≅ Lkgf)
    (t : Lf' ≅ Lgf) (w : Lkf' ≅ Lkgf)
    (pent : a ≪≫ c3 ≪≫ Functor.isoWhiskerRight c1 Lk ≪≫ Functor.associator _ _ _ =
      c4 ≪≫ Functor.isoWhiskerLeft Lf c2)
    (wh : c5 ≪≫ Functor.isoWhiskerRight t Lk = w ≪≫ c3) (F : C) :
    c2.inv.app (Lf.obj F) ≫ c4.inv.app F ≫ a.hom.app F ≫ w.inv.app F =
      Lk.map (c1.inv.app F) ≫ Lk.map (t.inv.app F) ≫ c5.inv.app F := by
  have hp := congrArg (fun e => e.hom.app F) pent
  have hw := congrArg (fun e => e.hom.app F) wh
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at hp hw
  have hw' : w.inv.app F = c3.hom.app F ≫ Lk.map (t.inv.app F) ≫ c5.inv.app F := by
    rw [← cancel_epi (w.hom.app F), Iso.hom_inv_id_app, ← Category.assoc, ← hw,
      Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
  rw [hw', ← cancel_epi (c2.hom.app (Lf.obj F)), Iso.hom_inv_id_app_assoc,
    ← cancel_epi (c4.hom.app F), Iso.hom_inv_id_app_assoc, ← Category.assoc (c4.hom.app F), ← hp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc Lk (c1.hom.app F), Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The pentagon and whisker laws at a sheaf, for general stacks. -/
private theorem rcspbPullSheaf {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {f' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (k : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (α : g ≫ f ≅ f')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    (rcspbCompIso hY hZ hW g k).inv.app
        ((inducedEtaleGeometricMorphism f hX hY).L.obj F) ≫
      (rcspbCompIso hX hY hW f (k ≫ g)).inv.app F ≫
      (rcspbTwoCellIso hX hW (Bicategory.associator k g f)).hom.app F ≫
      (rcspbTwoCellIso hX hW (Bicategory.whiskerLeftIso k α.symm)).inv.app F =
    (inducedEtaleGeometricMorphism k hZ hW).L.map
        ((rcspbCompIso hX hY hZ f g).inv.app F) ≫
      (inducedEtaleGeometricMorphism k hZ hW).L.map
        ((rcspbTwoCellIso hX hZ α.symm).inv.app F) ≫
      (rcspbCompIso hX hZ hW f' k).inv.app F := by
  obtain ⟨e₁, e₂, he₁, he₂, hpent⟩ := etaleRingedToposComposition_pentagon hX hY hZ hW f g k
  have hp := congrArg (fun η => η.toGeometricIso.alpha) hpent
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at hp
  rw [he₁, he₂] at hp
  have hassoc : (Sheaf.RingedToposMorphism.associator
        (inducedEtaleRingedToposMorphism f hX hY)
        (inducedEtaleRingedToposMorphism g hY hZ)
        (inducedEtaleRingedToposMorphism k hZ hW)).toGeometricIso.alpha =
      Functor.associator _ _ _ :=
    (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  rw [hassoc] at hp
  simp only [etaleRingedToposCompositionIso_toGeometricIso_alpha] at hp
  have hw := etaleTwoCellWhiskerComp_alpha hX hZ hY hW f g k α.symm
  simp only [etaleRingedToposCompositionIso_toGeometricIso_alpha] at hw
  exact rcspbPullAlg (rcspbCompIso hX hY hZ f g) (rcspbCompIso hY hZ hW g k)
    (rcspbCompIso hX hZ hW (g ≫ f) k) (rcspbCompIso hX hY hW f (k ≫ g))
    (rcspbCompIso hX hZ hW f' k) (rcspbTwoCellIso hX hW (Bicategory.associator k g f))
    (rcspbTwoCellIso hX hZ α.symm)
    (rcspbTwoCellIso hX hW (Bicategory.whiskerLeftIso k α.symm))
    hp hw F

/-- Composition of germ pullbacks, for general stacks. -/
private theorem rcspbPullGerm {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {f' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {f'' : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (k : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (m : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (he : m = k ≫ g)
    (α : g ≫ f ≅ f') (α' : k ≫ f' ≅ f'')
    {V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor}
    {V'' : AlgebraicSpaceEtaleObject W.toSchPseudofunctor}
    (s : (sectionPairPresheaf g V hY hZ).obj (op V'))
    (t : (sectionPairPresheaf k V' hZ hW).obj (op V''))
    (r : (sectionPairPresheaf m V hY hW).obj (op V''))
    (hr : HEq r (etaleCompositeSectionPair g k hY hZ hW V V' V'' s t))
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism f hX hY).L.obj F).obj.obj (op V)) :
    ((rcspbTwoCellIso hX hW (Bicategory.whiskerRightIso (eqToIso he) f ≪≫
        Bicategory.associator k g f ≪≫ Bicategory.whiskerLeftIso k α ≪≫ α')).app F).hom.hom.app
          (op V'') (((rcspbCompIso hX hY hW f m).inv.app F).hom.app (op V'')
            (rcspbGerm m hY hW r y)) =
      ((rcspbTwoCellIso hX hW α').app F).hom.hom.app (op V'')
        (((rcspbCompIso hX hZ hW f' k).inv.app F).hom.app (op V'')
          (rcspbGerm k hZ hW t
            (((rcspbTwoCellIso hX hZ α).app F).hom.hom.app (op V')
              (((rcspbCompIso hX hY hZ f g).inv.app F).hom.app (op V')
                (rcspbGerm g hY hZ s y))))) := by
  subst he
  obtain rfl := eq_of_heq hr
  have hid : Bicategory.whiskerRightIso (eqToIso (rfl : k ≫ g = k ≫ g)) f = Iso.refl _ := by
    apply Iso.ext
    simp
  rw [hid, Iso.refl_trans, rcspbTwoCellIso_trans, rcspbTwoCellIso_trans]
  rw [rcspbGerm_comp hY hZ hW g k s t y]
  have h1 := rcspbGerm_sheafMap k hZ hW t ((rcspbTwoCellIso hX hZ α).hom.app F)
    (((rcspbCompIso hX hY hZ f g).inv.app F).hom.app (op V') (rcspbGerm g hY hZ s y))
  have h2 := rcspbGerm_sheafMap k hZ hW t ((rcspbCompIso hX hY hZ f g).inv.app F)
    (rcspbGerm g hY hZ s y)
  have hS := rcspbPullSheaf hX hY hZ hW f g k α F
  rw [← rcspbWhiskerLeftIso_symm, rcspbTwoCellIso_symm, rcspbTwoCellIso_symm] at hS
  have hS' := congrArg (fun φ => φ.hom.app (op V'')
    (rcspbGerm k hZ hW t (rcspbGerm g hY hZ s y))) hS
  refine congrArg (fun z => ((rcspbTwoCellIso hX hW α').hom.app F).hom.app (op V'') z)
    (hS'.trans ?_)
  refine congrArg (fun z => ((rcspbCompIso hX hZ hW f' k).inv.app F).hom.app (op V'') z) ?_
  exact (congrArg (fun z => ((inducedEtaleGeometricMorphism k hZ hW).L.map
    ((rcspbTwoCellIso hX hZ α).hom.app F)).hom.app (op V'') z) h2).trans h1

/-- Pullback of sections at identity charts along a composite space map at
the canonical composite 2-cell is the iterated pullback. -/
theorem rcspbPB_comp {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' A'' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v'' : (ofAlgSpace A'').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (h' : A'' ⟶ A')
    (α : ofPresheafHom h.hom ≫ v ≅ v') (α' : ofPresheafHom h'.hom ≫ v' ≅ v'')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism v hX
      (algebraicSpace_isDeligneMumford A)).L.obj F).obj.obj
        (op (identityChart A))) :
    rcspbPB hX (h' ≫ h) (rcspbAlphaCompGen hX h h' α α') F y =
      rcspbPB hX h' α' F (rcspbPB hX h α F y) :=
  @rcspbPullGerm X (ofAlgSpace A) (ofAlgSpace A') (ofAlgSpace A'') hX
    (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
    (algebraicSpace_isDeligneMumford A'') v v' v'' (ofPresheafHom h.hom)
    (ofPresheafHom h'.hom) (ofPresheafHom (h' ≫ h).hom)
    (ofPresheafHom_comp_algSpace h'.hom h.hom) α α' (identityChart A) (identityChart A')
    (identityChart A'') (rcspbSpPair h) (rcspbSpPair h') (rcspbSpPair (h' ≫ h))
    (rcspbSpPair_comp_heq h h') F y

/-- Pullbacks along equal maps at corresponding 2-cells agree. -/
theorem rcspbPB_congr {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h h' : A' ⟶ A} (e : h = h') (α : ofPresheafHom h.hom ≫ v ≅ v')
    (α' : ofPresheafHom h'.hom ≫ v ≅ v')
    (hα : α = eqToIso (congrArg (fun k : A' ⟶ A => ofPresheafHom k.hom ≫ v) e) ≪≫ α')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism v hX
      (algebraicSpace_isDeligneMumford A)).L.obj F).obj.obj (op (identityChart A))) :
    rcspbPB hX h α F y = rcspbPB hX h' α' F y := by
  subst e
  have hα' : α = α' := hα.trans (Iso.refl_trans α')
  rw [hα']

/-- Bicategory algebra for the composite with an identity. -/
private theorem rcspbBicId {B : Type*} [CategoryTheory.Bicategory B] {a b c : B} {f : b ⟶ c} {f' : a ⟶ c}
    (i : b ⟶ b) (hi : i = 𝟙 b) (j m : a ⟶ b) (he : m = j ≫ i) (hm : m = j)
    (thin : ∀ x y : m ⟶ j, x = y) (β : j ≫ f ≅ f') :
    Bicategory.whiskerRightIso (eqToIso he) f ≪≫ Bicategory.associator j i f ≪≫
        Bicategory.whiskerLeftIso j
          (Bicategory.whiskerRightIso (eqToIso hi) f ≪≫ Bicategory.leftUnitor f) ≪≫ β =
      eqToIso (congrArg (· ≫ f) hm) ≪≫ β := by
  subst hi
  subst he
  have h1 : eqToHom (congrArg (· ≫ f) hm) = (Bicategory.rightUnitor j).hom ▷ f := by
    rw [thin (Bicategory.rightUnitor j).hom (eqToHom hm), Bicategory.eqToHom_whiskerRight]
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso.hom, h1]
  simp

/-- Section pairs into an algebraic space are determined by their space maps. -/
private theorem rcspbAlgSpacePairHeq {A B : AlgSpace.{u}} (hA : IsDeligneMumford (ofAlgSpace A))
    (hB : IsDeligneMumford (ofAlgSpace B))
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {g g' : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor}
    (hg : g = g') (s : (sectionPairPresheaf g V hA hB).obj (op W))
    (s' : (sectionPairPresheaf g' V hA hB).obj (op W)) (h1 : s.1 = s'.1) : HEq s s' := by
  subst hg
  obtain ⟨a, α⟩ := s
  obtain ⟨b, β⟩ := s'
  obtain rfl : a = b := h1
  exact heq_of_eq (congrArg (Sigma.mk a)
    (Iso.ext (@rcspbAlgSpaceThin W.V A _ _ α.hom β.hom)))

private theorem rcspbAlphaCompId {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (j : A' ⟶ A) (β : ofPresheafHom j.hom ≫ v ≅ v') :
    rcspbAlphaCompGen hX (𝟙 A) j (rcspbAlphaIdGen hX) β =
      eqToIso (congrArg (fun k : A' ⟶ A => ofPresheafHom k.hom ≫ v)
        (Category.comp_id j)) ≪≫ β :=
  @rcspbBicId _ _ (ofAlgSpace A').toSchPseudofunctor (ofAlgSpace A).toSchPseudofunctor
    X.toSchPseudofunctor v v' (ofPresheafHom (𝟙 A.obj))
    strongTrans_id_ofPresheafHom_algSpace.symm (ofPresheafHom j.hom)
    (ofPresheafHom (j ≫ 𝟙 A).hom) (ofPresheafHom_comp_algSpace j.hom (𝟙 A.obj))
    (congrArg (fun k : A' ⟶ A => ofPresheafHom k.hom) (Category.comp_id j))
    (fun x y => rcspbAlgSpaceThin x y) β

private theorem rcspbSheafIsoInjective {C : Type*} [Category C] {J : GrothendieckTopology C}
    {G H : Sheaf J (Type (u + 1))} (θ : G ≅ H) (U : Cᵒᵖ) :
    Function.Injective (θ.hom.hom.app U) := by
  have key : ∀ z, θ.inv.hom.app U (θ.hom.hom.app U z) = z := fun z =>
    congrArg (fun φ : G ⟶ G => φ.hom.app U z) θ.hom_inv_id
  intro a b h
  exact (key a).symm.trans ((congrArg (θ.inv.hom.app U) h).trans (key b))

private theorem rcspbGermSpPairInjective {A : AlgSpace.{u}} (e : (identityChart A).V = A)
    (G : Sheaf (etaleTopology (ofAlgSpace A).toSchPseudofunctor) (Type (u + 1))) :
    Function.Injective (fun y : G.obj.obj (op (identityChart A)) =>
      @rcspbGerm (ofAlgSpace A) (ofAlgSpace (identityChart A).V)
        (ofPresheafHom (eqToHom e).hom)
        (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford (identityChart A).V)
        (identityChart A) (identityChart (identityChart A).V)
        (rcspbSpPair (eqToHom e)) G y) := by
  have he : ofPresheafHom (eqToHom e).hom = (identityChart A).v :=
    rcspbOfPresheafHom_eqToHom_identityChart (A := A)
  have h1 : (rcspbSpPair (eqToHom e)).1 =
      (rcspbPairId (algebraicSpace_isDeligneMumford A) (identityChart A)).1 := by
    simp only [rcspbSpPair, rcspbPairId, eqToHom_trans]
  have hs := @rcspbAlgSpacePairHeq A (identityChart A).V (algebraicSpace_isDeligneMumford A)
    (algebraicSpace_isDeligneMumford (identityChart A).V) (identityChart A)
    (identityChart (identityChart A).V) _ _ he (rcspbSpPair (eqToHom e))
    (rcspbPairId (algebraicSpace_isDeligneMumford A) (identityChart A)) h1
  intro y y' hy
  refine (rcspbGermIdEquiv_bijective (algebraicSpace_isDeligneMumford A)
    (identityChart A) G).1 ?_
  have k1 := @rcspbGerm_eqToIso_app (ofAlgSpace A) (ofAlgSpace (identityChart A).V)
    (algebraicSpace_isDeligneMumford A)
    (algebraicSpace_isDeligneMumford (identityChart A).V) _ _ he (identityChart A)
    (identityChart (identityChart A).V) _ _ hs G
  exact (k1 y).symm.trans ((congrArg _ hy).trans (k1 y'))

/-- Pullback at the canonical identity 2-cell is the identity. -/
theorem rcspbPB_id {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism v hX
      (algebraicSpace_isDeligneMumford A)).L.obj F).obj.obj (op (identityChart A))) :
    rcspbPB hX (𝟙 A) (rcspbAlphaIdGen hX) F y = y := by
  have hc := rcspbPB_comp hX (𝟙 A) (eqToHom (identityChart_underlying A))
    (rcspbAlphaIdGen hX (v := v)) (Iso.refl _) F y
  have hc' := (rcspbPB_congr hX (Category.comp_id _) _ _
    (rcspbAlphaCompId hX (eqToHom (identityChart_underlying A)) (Iso.refl _)) F y).symm.trans hc
  simp only [rcspbPB] at hc'
  exact (rcspbGermSpPairInjective (identityChart_underlying A) _
    (rcspbSheafIsoInjective ((rcspbCompIso hX (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford (identityChart A).V) v
        (ofPresheafHom (eqToHom (identityChart_underlying A)).hom)).app F).symm _
      (rcspbSheafIsoInjective ((rcspbTwoCellIso hX
        (algebraicSpace_isDeligneMumford (identityChart A).V) (Iso.refl _)).app F) _
          hc'))).symm

/-- Pure functor algebra for pullback over a space. -/
private theorem rcspbOverAlg {C D E G : Type*} [Category C] [Category D] [Category E] [Category G]
    {Lf : C ⥤ D} {Lg : D ⥤ E} {Lk : E ⥤ G} {Lg2 : D ⥤ G} {Lgf : C ⥤ E} {Lkg : D ⥤ G}
    {Lkgf Lkgf' Lkf' : C ⥤ G}
    (c1 : Lgf ≅ Lf ⋙ Lg) (c2 : Lkg ≅ Lg ⋙ Lk) (c3 : Lkgf ≅ Lgf ⋙ Lk)
    (c4 : Lkgf' ≅ Lf ⋙ Lkg) (c5 : Lkf' ≅ Lf ⋙ Lg2) (a : Lkgf' ≅ Lkgf)
    (t : Lkg ≅ Lg2) (w : Lkgf' ≅ Lkf')
    (pent : a ≪≫ c3 ≪≫ Functor.isoWhiskerRight c1 Lk ≪≫ Functor.associator _ _ _ =
      c4 ≪≫ Functor.isoWhiskerLeft Lf c2)
    (whisk : w ≪≫ c5 = c4 ≪≫ Functor.isoWhiskerLeft Lf t) (F : C) :
    c2.inv.app (Lf.obj F) ≫ t.hom.app (Lf.obj F) ≫ c5.inv.app F =
      Lk.map (c1.inv.app F) ≫ c3.inv.app F ≫ a.inv.app F ≫ w.hom.app F := by
  have hp := congrArg (fun e => e.hom.app F) pent
  have hw := congrArg (fun e => e.hom.app F) whisk
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at hp hw
  have hw' : w.hom.app F = c4.hom.app F ≫ t.hom.app (Lf.obj F) ≫ c5.inv.app F := by
    have h := congrArg (· ≫ c5.inv.app F) hw
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h
    exact h
  have hp' : a.inv.app F ≫ c4.hom.app F =
      c3.hom.app F ≫ Lk.map (c1.hom.app F) ≫ c2.inv.app (Lf.obj F) := by
    have h := congrArg (· ≫ c2.inv.app (Lf.obj F)) hp
    rw [Category.assoc (c4.hom.app F) (c2.hom.app (Lf.obj F)) (c2.inv.app (Lf.obj F)),
      Iso.hom_inv_id_app] at h
    have h2 := congrArg (a.inv.app F ≫ ·) h
    rw [← Category.assoc (a.inv.app F) (a.hom.app F ≫ c3.hom.app F ≫ Lk.map (c1.hom.app F))
        (c2.inv.app (Lf.obj F)),
      ← Category.assoc (a.inv.app F) (a.hom.app F)
        (c3.hom.app F ≫ Lk.map (c1.hom.app F)),
      Iso.inv_hom_id_app, Category.id_comp,
      Category.assoc (c3.hom.app F) (Lk.map (c1.hom.app F)) (c2.inv.app (Lf.obj F))] at h2
    exact (Category.comp_id (a.inv.app F ≫ c4.hom.app F)).symm.trans
      ((Category.assoc (a.inv.app F) (c4.hom.app F) (𝟙 (Lkg.obj (Lf.obj F)))).trans h2.symm)
  have hp'' : (c3.inv.app F ≫ a.inv.app F) ≫ c4.hom.app F =
      Lk.map (c1.hom.app F) ≫ c2.inv.app (Lf.obj F) := by
    rw [Category.assoc (c3.inv.app F) (a.inv.app F) (c4.hom.app F), hp',
      ← Category.assoc (c3.inv.app F) (c3.hom.app F)
        (Lk.map (c1.hom.app F) ≫ c2.inv.app (Lf.obj F)),
      Iso.inv_hom_id_app, Category.id_comp]
  rw [hw']
  simp only [← Category.assoc]
  refine (cancel_mono (c5.inv.app F)).mpr ?_
  refine (cancel_mono (t.hom.app (Lf.obj F))).mpr ?_
  rw [Category.assoc (Lk.map (c1.inv.app F) ≫ c3.inv.app F) (a.inv.app F) (c4.hom.app F),
    Category.assoc (Lk.map (c1.inv.app F)) (c3.inv.app F) (a.inv.app F ≫ c4.hom.app F),
    ← Category.assoc (c3.inv.app F) (a.inv.app F) (c4.hom.app F), hp'',
    ← Category.assoc (Lk.map (c1.inv.app F)) (Lk.map (c1.hom.app F)) (c2.inv.app (Lf.obj F)),
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The pentagon and whisker-second laws at a sheaf, for general stacks. -/
theorem rcspbOverSheaf {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {u' : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (u : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (k : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (γ : k ≫ u ≅ u')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    (rcspbCompIso hY hZ hW u k).inv.app
        ((inducedEtaleGeometricMorphism w hX hY).L.obj F) ≫
      (rcspbTwoCellIso hY hW γ).hom.app
        ((inducedEtaleGeometricMorphism w hX hY).L.obj F) ≫
      (rcspbCompIso hX hY hW w u').inv.app F =
    (inducedEtaleGeometricMorphism k hZ hW).L.map
        ((rcspbCompIso hX hY hZ w u).inv.app F) ≫
      (rcspbCompIso hX hZ hW (u ≫ w) k).inv.app F ≫
      (rcspbTwoCellIso hX hW ((Bicategory.associator k u w).symm ≪≫
        Bicategory.whiskerRightIso γ w)).hom.app F := by
  obtain ⟨e₁, e₂, he₁, he₂, hpent⟩ := etaleRingedToposComposition_pentagon hX hY hZ hW w u k
  have hp := congrArg (fun η => η.toGeometricIso.alpha) hpent
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha] at hp
  rw [he₁, he₂] at hp
  have hassoc : (Sheaf.RingedToposMorphism.associator
        (inducedEtaleRingedToposMorphism w hX hY)
        (inducedEtaleRingedToposMorphism u hY hZ)
        (inducedEtaleRingedToposMorphism k hZ hW)).toGeometricIso.alpha =
      Functor.associator _ _ _ :=
    (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  rw [hassoc] at hp
  simp only [etaleRingedToposCompositionIso_toGeometricIso_alpha] at hp
  have hw := etaleTwoCellWhiskerSecondComp_alpha hX hY hW w γ
  simp only [etaleRingedToposCompositionIso_toGeometricIso_alpha] at hw
  rw [rcspbTwoCellIso_trans, rcspbTwoCellIso_symm]
  exact rcspbOverAlg (rcspbCompIso hX hY hZ w u) (rcspbCompIso hY hZ hW u k)
    (rcspbCompIso hX hZ hW (u ≫ w) k) (rcspbCompIso hX hY hW w (k ≫ u))
    (rcspbCompIso hX hY hW w u') (rcspbTwoCellIso hX hW (Bicategory.associator k u w))
    (rcspbTwoCellIso hY hW γ)
    (rcspbTwoCellIso hX hW (Bicategory.whiskerRightIso γ w))
    hp hw F

set_option backward.isDefEq.respectTransparency false in
/-- The canonical 2-cell for a composite space map over a stack, for the
pullback over the middle space comparison. -/
noncomputable def rcspbAlphaOverGen {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    {A A' T : AlgSpace.{u}}
    {w : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (j : T ⟶ A')
    (γ : ofPresheafHom j.hom ≫ ofPresheafHom h.hom ≅ ofPresheafHom (j ≫ h).hom) :
    ofPresheafHom j.hom ≫ ((ofPresheafHom h.hom).vcomp w) ≅
      (ofPresheafHom (j ≫ h).hom).vcomp w :=
  (Bicategory.associator (ofPresheafHom j.hom) (ofPresheafHom h.hom) w).symm ≪≫
    Bicategory.whiskerRightIso γ w

/-- Defining formula for the canonical composite 2-cell over a space. -/
theorem rcspbAlphaOverGen_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' T : AlgSpace.{u}}
    {w : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (j : T ⟶ A')
    (γ : ofPresheafHom j.hom ≫ ofPresheafHom h.hom ≅ ofPresheafHom (j ≫ h).hom) :
    rcspbAlphaOverGen hX h j γ =
      (Bicategory.associator (ofPresheafHom j.hom) (ofPresheafHom h.hom) w).symm ≪≫
        Bicategory.whiskerRightIso γ w := by
  simp only [rcspbAlphaOverGen]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback over a stack along a composite space map at the canonical
composite 2-cell, at a germ: the germ at the composite pasted pair. -/
theorem rcspbPB_overSpace_germ {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' T : AlgSpace.{u}}
    {w : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (j : T ⟶ A')
    (γ : ofPresheafHom j.hom ≫ ofPresheafHom h.hom ≅ ofPresheafHom (j ≫ h).hom)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (s1 : (sectionPairPresheaf w W hX (algebraicSpace_isDeligneMumford A)).obj
      (op (identityChart A)))
    (x : F.obj.obj (op W)) :
    rcspbPB hX j (rcspbAlphaOverGen hX h j γ) F
        (@rcspbGerm X (ofAlgSpace A') ((ofPresheafHom h.hom).vcomp w) hX
          (algebraicSpace_isDeligneMumford A') W (identityChart A')
          (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') w
            (ofPresheafHom h.hom) hX
            (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
            W (identityChart A) (identityChart A') s1 (rcspbSpPair h)) F x) =
      @rcspbGerm X (ofAlgSpace T) ((ofPresheafHom (j ≫ h).hom).vcomp w) hX
        (algebraicSpace_isDeligneMumford T) W (identityChart T)
        (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace T) w
          (ofPresheafHom (j ≫ h).hom) hX
          (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford T)
          W (identityChart A) (identityChart T) s1
          (rcspbPastedPair (algebraicSpace_isDeligneMumford A) j γ (rcspbSpPair h))) F x := by
  have hfst : (rcspbPastedPair hX j (rcspbAlphaOverGen hX h j γ)
        (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') w
          (ofPresheafHom h.hom) hX
          (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
          W (identityChart A) (identityChart A') s1 (rcspbSpPair h))).1 =
      (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace T) w
        (ofPresheafHom (j ≫ h).hom) hX
        (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford T)
        W (identityChart A) (identityChart T) s1
        (rcspbPastedPair (algebraicSpace_isDeligneMumford A) j γ (rcspbSpPair h))).1 := by
    show (@etaleCompositeSectionPair X (ofAlgSpace A') (ofAlgSpace T)
        ((ofPresheafHom h.hom).vcomp w) (ofPresheafHom j.hom) hX
        (algebraicSpace_isDeligneMumford A') (algebraicSpace_isDeligneMumford T)
        W (identityChart A') (identityChart T)
        (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') w
          (ofPresheafHom h.hom) hX
          (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
          W (identityChart A) (identityChart A') s1 (rcspbSpPair h))
        (rcspbSpPair j)).1 = _
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst,
      etaleCompositeSectionPair_fst]
    show _ = (@etaleCompositeSectionPair (ofAlgSpace A) (ofAlgSpace A') (ofAlgSpace T)
        (ofPresheafHom h.hom) (ofPresheafHom j.hom)
        (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
        (algebraicSpace_isDeligneMumford T)
        (identityChart A) (identityChart A') (identityChart T)
        (rcspbSpPair h) (rcspbSpPair j)).1 ≫ s1.1
    rw [etaleCompositeSectionPair_fst, Category.assoc]
  have hpair : rcspbPastedPair hX j (rcspbAlphaOverGen hX h j γ)
        (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') w
          (ofPresheafHom h.hom) hX
          (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
          W (identityChart A) (identityChart A') s1 (rcspbSpPair h)) =
      @etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace T) w
        (ofPresheafHom (j ≫ h).hom) hX
        (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford T)
        W (identityChart A) (identityChart T) s1
        (rcspbPastedPair (algebraicSpace_isDeligneMumford A) j γ (rcspbSpPair h)) := by
    refine Sigma.ext hfst ?_
    refine rcspbIso_heq_of_app hfst rfl _ _ ?_
    intro S x
    simp only [rcspbPastedPair, rcspbPairTransportIso, CategoryTheory.ObjectProperty.homMk_hom,
      TypeCat.ofHom_apply]
    have hpoint : (ConcreteCategory.hom ((@etaleCompositeSectionPair (ofAlgSpace A) (ofAlgSpace A') (ofAlgSpace T)
          (ofPresheafHom h.hom) (ofPresheafHom j.hom)
          (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
          (algebraicSpace_isDeligneMumford T)
          (identityChart A) (identityChart A') (identityChart T)
          (rcspbSpPair h) (rcspbSpPair j)).fst.hom.app S.as)) x.down.as =
        (ConcreteCategory.hom (((rcspbSpPair h).fst).hom.app S.as))
          ((ConcreteCategory.hom (((rcspbSpPair j).fst).hom.app S.as)) x.down.as) := by
      rw [etaleCompositeSectionPair_fst]
      simp
    refine heq_of_eq ?_
    simp [rcspbAlphaOverGen, etaleCompositeSectionPair_snd_app,
      CategoryTheory.Category.assoc]
    rw [show ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom h.hom) w).app S).toFunctor.map
          (((rcspbSpPair j).2.hom.as.app S).toNatTrans.app x) =
        (w.app S).toFunctor.map (((ofPresheafHom h.hom).app S).toFunctor.map
          (((rcspbSpPair j).2.hom.as.app S).toNatTrans.app x)) from rfl]
    congr 1
    exact (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg _ (CategoryTheory.Category.id_comp _)).trans (CategoryTheory.Category.assoc _ _ _))
  rw [rcspbPB_germ hX j (rcspbAlphaOverGen hX h j γ) F
    (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') w
      (ofPresheafHom h.hom) hX
      (algebraicSpace_isDeligneMumford A) (algebraicSpace_isDeligneMumford A')
      W (identityChart A) (identityChart A') s1 (rcspbSpPair h)) x, hpair]

/-- Defining formula for the canonical composite 2-cell. -/
theorem rcspbAlphaCompGen_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' A'' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v'' : (ofAlgSpace A'').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (h' : A'' ⟶ A')
    (α : ofPresheafHom h.hom ≫ v ≅ v') (α' : ofPresheafHom h'.hom ≫ v' ≅ v'') :
    rcspbAlphaCompGen hX h h' α α' =
      Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace h'.hom h.hom)) _ ≪≫
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ α ≪≫ α' := by
  simp only [rcspbAlphaCompGen]

/-- Defining formula for the canonical identity 2-cell. -/
theorem rcspbAlphaIdGen_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor} :
    rcspbAlphaIdGen hX (v := v) =
      Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
        Bicategory.leftUnitor _ := by
  simp only [rcspbAlphaIdGen]

end HodgeAtoms.Stack
