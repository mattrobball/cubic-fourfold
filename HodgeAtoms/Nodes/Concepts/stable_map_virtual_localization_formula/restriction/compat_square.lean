module

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso.api
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.cochain_square

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Oet(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Et(" f ", " hY ", " hX ")" => inducedEtaleRingedToposMorphism f hY hX

/-- Conjugating by two squares written with inverse composition comparisons. -/
private theorem conj_three {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {i : C ⥤ D} {h : E ⥤ F} {p a : C ⥤ E} {q b : D ⥤ F} {u v u' v' : C ⥤ F}
    {s₁ : i ⋙ q ≅ u} {s₂ : u ≅ v} {s₃ : p ⋙ h ≅ v} {t₁ : i ⋙ b ≅ u'} {t₂ : u' ≅ v'}
    {t₃ : a ⋙ h ≅ v'} {x₁ : u ≅ i ⋙ q} {x₃ : v ≅ p ⋙ h} {y₁ : u' ≅ i ⋙ b} {y₃ : v' ≅ a ⋙ h}
    (h₁ : s₁ = x₁.symm) (h₃ : s₃ = x₃.symm) (k₁ : t₁ = y₁.symm) (k₃ : t₃ = y₃.symm)
    (M : C) (δ : p.obj M ≅ a.obj M) :
    ((s₁ ≪≫ s₂ ≪≫ s₃.symm).app M ≪≫ h.mapIso δ ≪≫ ((t₁ ≪≫ t₂ ≪≫ t₃.symm).app M).symm).hom =
      (x₁.symm ≪≫ s₂ ≪≫ x₃).hom.app M ≫ h.map δ.hom ≫ (y₁.symm ≪≫ t₂ ≪≫ y₃).inv.app M := by
  subst h₁ h₃ k₁ k₃
  rfl

/-- The square comparison of derived pullbacks along a 2-cell of stacks is computed by the square
comparison of the termwise pullbacks. -/
theorem dmDerivedPullbackSquareOfTwoCell_cochain {W Y V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Y X) (a : StackInGroupoids.Hom W Y)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : (a ≫ q : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ b ≫ p)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    [∀ {A B : StackInGroupoids.{u}} (φ : RingedToposMorphism Oet(A) Oet(B)),
      (modulePullback Oet(A) Oet(B) φ).Additive]
    (K : CochainComplex (DifferentialStackModules X) ℤ) :
    ((dmDerivedPullbackSquareOfTwoCell q a p b c hX hY hV hW).app (DerivedCategory.Q.obj K)).hom ≫
        (ringedToposTotalLeftPullback Oet(V) Oet(W) Et(b, hV, hW)).map
          ((ringedToposPullbackCochainComparison Oet(X) Oet(V) Et(p, hX, hV)).app K) ≫
        (ringedToposPullbackCochainComparison Oet(V) Oet(W) Et(b, hV, hW)).app
          (((modulePullback Oet(X) Oet(V) Et(p, hX, hV)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) =
      ((ringedToposTotalLeftPullback Oet(Y) Oet(W) Et(a, hY, hW)).map
          ((ringedToposPullbackCochainComparison Oet(X) Oet(Y) Et(q, hX, hY)).app K) ≫
        (ringedToposPullbackCochainComparison Oet(Y) Oet(W) Et(a, hY, hW)).app
          (((modulePullback Oet(X) Oet(Y) Et(q, hX, hY)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          ((etaleModuleCompIso q a hX hY hW).symm ≪≫
            modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hW c) ≪≫
            etaleModuleCompIso p b hX hV hW) (ComplexShape.up ℤ)).hom.app K) := by
  have h₁ := pullbackComposite_cochain (etaleRingedToposCompositionIso q a hX hY hW)
    (dmDerivedPullbackCompIso q a hX hY hW) (dmDerivedPullbackCompIso_eq q a hX hY hW)
    (etaleModuleCompIso q a hX hY hW) (etaleModuleCompIso_eq q a hX hY hW) K
  have h₃ := pullbackComposite_cochain (etaleRingedToposCompositionIso p b hX hV hW)
    (dmDerivedPullbackCompIso p b hX hV hW) (dmDerivedPullbackCompIso_eq p b hX hV hW)
    (etaleModuleCompIso p b hX hV hW) (etaleModuleCompIso_eq p b hX hV hW) K
  have h₂ : (dmEtaleDerivedTwoMorphism hX hW c).hom.app (DerivedCategory.Q.obj K) ≫ _ = _ :=
    (congrArg (fun z => z.hom.app (DerivedCategory.Q.obj K) ≫ _)
      (dmEtaleDerivedTwoMorphism_eq hX hW c)).trans
      (ringedToposCochainComparison_twoIso (etaleRingedToposTwoCellIso hX hW c) K)
  have hinv := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (mapHomologicalComplex_symm_app (etaleModuleCompIso q a hX hY hW) K)).trans
      (DerivedCategory.Q.map_id _))
  rw [mapHomologicalComplex_trans_app, mapHomologicalComplex_trans_app, DerivedCategory.Q.map_comp,
    DerivedCategory.Q.map_comp]
  exact comparisonSquare_three
    (s₁ := (dmDerivedPullbackCompIso q a hX hY hW).app (DerivedCategory.Q.obj K))
    (s₂ := (dmEtaleDerivedTwoMorphism hX hW c).app (DerivedCategory.Q.obj K))
    (s₃ := (dmDerivedPullbackCompIso p b hX hV hW).app (DerivedCategory.Q.obj K)) h₁ hinv h₂ h₃

unseal dmModulePullback in
/-- The restricted descent isomorphism of a module, written with the comparisons of ringed topoi. -/
theorem fixedModuleDescentIso_hom_eq
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (M : DifferentialStackModules X)
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M) :
    (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).hom =
      ((etaleModuleCompIso i p' hX hF hTF).symm ≪≫
        modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hTF before) ≪≫
        etaleModuleCompIso p h hX hTX hTF).hom.app M ≫
      (modulePullback Oet(TX) Oet(TF) Et(h, hTX, hTF)).map δ.hom ≫
      ((etaleModuleCompIso i a' hX hF hTF).symm ≪≫
        modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hTF after) ≪≫
        etaleModuleCompIso a h hX hTX hTF).inv.app M :=
  (congrArg Iso.hom (fixedModuleDescentIso_def i h p a p' a' before after hX hF hTX hTF M δ)).trans
    (conj_three (dmModulePullbackComp_eq_etaleModuleCompIso p' i hTF hF hX)
      (dmModulePullbackComp_eq_etaleModuleCompIso h p hTF hTX hX)
      (dmModulePullbackComp_eq_etaleModuleCompIso a' i hTF hF hX)
      (dmModulePullbackComp_eq_etaleModuleCompIso h a hTF hTX hX) M δ)

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

unseal dmModulePullback in
/-- If the descent isomorphism of a complex is computed by linearizations of its terms, then the
restricted descent isomorphism of the restricted complex is computed by the restricted
linearizations. -/
theorem restricted_cochainPresentationCompatSquare
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (act : DmStackGroupAction (G := H) X toBase)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford (tripDom (G := H) toBase))
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (before : (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩ ≫ i :
        (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
      h ≫ groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
    (after : (actF.smul ≫ i :
        (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
      h ≫ act.smul)
    (K : CochainComplex (DifferentialStackModules X) ℤ)
    (desc : EquivariantActionGroupoidDescent S H hX act (DerivedCategory.Q.obj K) hDX
      (smallEtaleHasDerivedCategory _) hTX (smallEtaleHasDerivedCategory _))
    (L : ∀ n, DmStackModuleLinearization S H hX act hDX hTX (K.X n))
    (hd : ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
        hX hDX).map (K.d n (n + 1)) ≫ (L (n + 1)).lin.hom =
      (L n).lin.hom ≫ (dmModulePullback act.smul hX hDX).map (K.d n (n + 1)))
    (hc : CochainPresentationCompatSquare hX act hDX hTX desc K L hd (Iso.refl _))
    [(dmModulePullback i hX hF).Additive]
    (desc' : EquivariantActionGroupoidDescent S G hF actF
      ((dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K)) hDF
      (smallEtaleHasDerivedCategory _) hTF (smallEtaleHasDerivedCategory _))
    (hdesc : desc'.descentIso = fixedObstructionDescentIso i h
      (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
      hX hF hDX hDF (DerivedCategory.Q.obj K) desc.descentIso)
    (L' : ∀ n, DmStackModuleLinearization S G hF actF hDF hTF
      ((((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X n))
    (hL : ∀ n, (L' n).lin = fixedModuleDescentIso i h
      (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
      hX hF hDX hDF (K.X n) (L n).lin)
    (hd' : ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
        hF hDF).map ((((dmModulePullback i hX hF).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).d n (n + 1)) ≫ (L' (n + 1)).lin.hom =
      (L' n).lin.hom ≫ (dmModulePullback actF.smul hF hDF).map
        ((((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d n (n + 1)))
    (e : DerivedCategory.Q.obj
        (((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K))
    (he : e.inv = (ringedToposPullbackCochainComparison Oet(X) Oet(F) Et(i, hX, hF)).app K) :
    CochainPresentationCompatSquare hF actF hDF hTF desc'
      (((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L' hd' e := by
  have hadd {A B : StackInGroupoids.{u}} (φ : RingedToposMorphism Oet(A) Oet(B)) :
      (modulePullback Oet(A) Oet(B) φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  rw [CochainPresentationCompatSquare_iff] at hc ⊢
  dsimp only at hc ⊢
  have hδ := congrArg Iso.hom (hdesc.trans (fixedObstructionDescentIso_def i h _ _ _ _ before after
    hX hF hDX hDF (DerivedCategory.Q.obj K) desc.descentIso))
  have hc' := hc
  rw [Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp] at hc'
  rw [hδ]
  exact restrictedPullbackComparison _ _ K _ _
    (dmDerivedPullbackSquareOfTwoCell_cochain i _ _ h before hX hF hDX hDF K)
    (dmDerivedPullbackSquareOfTwoCell_cochain i _ _ h after hX hF hDX hDF K)
    desc.descentIso _ hc' e he _
    (fun n => (congrArg Iso.hom (hL n)).trans
      (fixedModuleDescentIso_hom_eq i h _ _ _ _ before after hX hF hDX hDF (K.X n) (L n).lin))

end HodgeAtoms
