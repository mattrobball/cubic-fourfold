module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.bicategory

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

theorem sqPresentationPQGen {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A A₂ : RelativeDmCotangentPresentation f) :
    ∃ (B : RelativeDmCotangentPresentation f)
      (P : RelativeDmCotangentPresentationMap A B (𝟙 X.toSchPseudofunctor)
        (𝟙 S.toSchPseudofunctor)
        ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm))
      (Q : RelativeDmCotangentPresentationMap A₂ B (𝟙 X.toSchPseudofunctor)
        (𝟙 S.toSchPseudofunctor)
        ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm)),
      IsIso (Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack) ∧
      (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
          (dmCotangentPresentationIso hX hS f A).hom ≫
        P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack =
      (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
          (dmCotangentPresentationIso hX hS f A₂).hom ≫
        Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack ∧
      (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack f f
        (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
        ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app
          (A₂.cotangentObject hX hS.isAlgebraicStack) ≫
        Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack =
      P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := by
  obtain ⟨B, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A₂
    (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm)
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  have hQiso : IsIso (Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack) :=
    relativeDmCotangentRefinement_isIso Q het hX hS.isAlgebraicStack
  haveI := hQiso
  have hP := dmCotangentPresentationIso_naturality_map hX hS hX hS
    (Iso.refl (𝟙 X.toSchPseudofunctor))
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) P
  have hQ := dmCotangentPresentationIso_naturality_map hX hS hX hS
    (Iso.refl (𝟙 X.toSchPseudofunctor))
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) Q
  have ht1 : (dmEtaleDerivedTwoMorphism hX hX
        (Iso.refl (𝟙 X.toSchPseudofunctor))).inv.app
        (A.cotangentObject hX hS.isAlgebraicStack) =
      𝟙 ((dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj
        (A.cotangentObject hX hS.isAlgebraicStack)) :=
    sqTwoMorphismRefl hX _
  have ht2 : (dmEtaleDerivedTwoMorphism hX hX
        (Iso.refl (𝟙 X.toSchPseudofunctor))).inv.app
        (A₂.cotangentObject hX hS.isAlgebraicStack) =
      𝟙 ((dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj
        (A₂.cotangentObject hX hS.isAlgebraicStack)) :=
    sqTwoMorphismRefl hX _
  have step1 : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A).hom ≫
      P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack =
    (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A).hom ≫
      (dmEtaleDerivedTwoMorphism hX hX
        (Iso.refl (𝟙 X.toSchPseudofunctor))).inv.app
        (A.cotangentObject hX hS.isAlgebraicStack) ≫
      P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := by
    rw [ht1]; simp
  have step3 : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A₂).hom ≫
      (dmEtaleDerivedTwoMorphism hX hX
        (Iso.refl (𝟙 X.toSchPseudofunctor))).inv.app
        (A₂.cotangentObject hX hS.isAlgebraicStack) ≫
      Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack =
    (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A₂).hom ≫
      Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := by
    rw [ht2]; simp
  have hPQ : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A).hom ≫
      P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack =
    (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A₂).hom ≫
      Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack :=
    step1.trans ((hP.trans hQ.symm).trans step3)
  have href := relativeDmCotangentDescent_refinement
    (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm)
    A A₂ hX hX hS.isAlgebraicStack hS.isAlgebraicStack B P Q
  exact ⟨B, P, Q, hQiso, hPQ, href⟩

theorem sqPresentationIsoNaturalityGen {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A A₂ : RelativeDmCotangentPresentation f) :
    (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map
        (dmCotangentPresentationIso hX hS f A).hom ≫
      (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack f f
        (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
        ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val =
    (dmDerivedPullbackIdentityIso X hX).hom.app (dmEtaleCotangentComplex f hX hS) ≫
      (dmCotangentPresentationIso hX hS f A₂).hom := by
  obtain ⟨B, P, Q, hQiso, hPQ, href⟩ := sqPresentationPQGen hX hS A A₂
  haveI := hQiso
  let F := dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX
  let I := dmDerivedPullbackIdentityIso X hX
  let E := dmEtaleCotangentComplex f hX hS
  let isoA := dmCotangentPresentationIso hX hS f A
  let isoA₂ := dmCotangentPresentationIso hX hS f A₂
  let desc := RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack f f
    (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂
  let m := I.inv.app (A₂.cotangentObject hX hS.isAlgebraicStack) ≫
    Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack
  haveI hm : IsIso m := inferInstance
  haveI : Mono m := IsIso.mono_of_iso _
  apply (cancel_mono m).mp
  have hnat := I.inv.naturality isoA₂.hom
  simp only [Functor.id_map] at hnat
  calc (F.map isoA.hom ≫ desc.val) ≫ m
      = F.map isoA.hom ≫ (desc.val ≫ m) := by simp only [Category.assoc]
    _ = F.map isoA.hom ≫ P.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := by
        rw [href]
    _ = F.map isoA₂.hom ≫ Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := hPQ
    _ = (I.hom.app E ≫ isoA₂.hom) ≫ m := by
        symm
        calc (I.hom.app E ≫ isoA₂.hom) ≫ m
            = I.hom.app E ≫ (isoA₂.hom ≫ (I.inv.app (A₂.cotangentObject hX hS.isAlgebraicStack) ≫
                Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack)) := by
                simp only [m, Category.assoc]
          _ = I.hom.app E ≫ ((isoA₂.hom ≫ I.inv.app (A₂.cotangentObject hX hS.isAlgebraicStack)) ≫
                Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack) := by
                simp only [Category.assoc]
          _ = I.hom.app E ≫
                ((I.inv.app E ≫ F.map isoA₂.hom) ≫
                  Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack) := by
                rw [hnat]
                rfl
          _ = (I.hom.app E ≫ I.inv.app E) ≫
                (F.map isoA₂.hom ≫
                  Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack) := by
                simp only [Category.assoc]
          _ = F.map isoA₂.hom ≫
                Q.cotangentMap hX hX hS.isAlgebraicStack hS.isAlgebraicStack := by
                rw [Iso.hom_inv_id_app, Category.id_comp]

theorem sqEqAGen {X S U C : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : U.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {h : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {F : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (eF : F ≫ f ≅ p' ≫ h)
    (A A₂ : RelativeDmCotangentPresentation f) (A₂' : RelativeDmCotangentPresentation p') :
    (dmStackDerivedPullback F hX hU).map
        ((RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack f f
          (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
          ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂).val) ≫
      (RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A₂ A₂').val =
    (dmStackDerivedPullback F hX hU).map
        ((dmDerivedPullbackIdentityIso X hX).hom.app
          (A.cotangentObject hX hS.isAlgebraicStack)) ≫
      (RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A A₂').val := by
  have hp1 := sqPaste hX hX hU hS.isAlgebraicStack hS.isAlgebraicStack hC
    (f := f) (f' := f) (f'' := p')
    (g := 𝟙 X.toSchPseudofunctor) (h := 𝟙 S.toSchPseudofunctor)
    (e := (Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm)
    (g' := F) (h' := h) (e' := eF) A A₂ A₂'
  have ht1 := sqDescTransport hX hU hS.isAlgebraicStack hC
    (Bicategory.rightUnitor F) (Bicategory.rightUnitor h)
    (sqRightCompat (f' := f) (f'' := p') (g' := F) (h' := h) (e' := eF)) A A₂'
  have hRU : (dmEtaleDerivedTwoMorphism hX hU (Bicategory.rightUnitor F)).hom.app
        (A.cotangentObject hX hS.isAlgebraicStack) =
      (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) F hX hX hU).hom.app
        (A.cotangentObject hX hS.isAlgebraicStack) ≫
      (dmStackDerivedPullback F hX hU).map
        ((dmDerivedPullbackIdentityIso X hX).hom.app
          (A.cotangentObject hX hS.isAlgebraicStack)) := by
    rw [dmEtaleDerivedPullbackRightUnit hX hU F]
    simp [Category.assoc]
  apply (cancel_epi ((dmDerivedPullbackCompIso
    (𝟙 X.toSchPseudofunctor) F hX hX hU).hom.app
    (A.cotangentObject hX hS.isAlgebraicStack))).mp
  exact hp1.symm.trans (ht1.symm.trans
      ((congrArg (· ≫ (RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC
        f p' F h eF A A₂').val) hRU).trans (Category.assoc _ _ _)))

theorem sqDifferentialPart2Abstract {C D : Type*} [Category C] [Category D]
    (Fmap : C ⥤ D) (F0 : C ⥤ C) (I : F0 ≅ 𝟭 C)
    {E E0 A A₂ : C} {T : D} (q : E0 ⟶ E) (isoA : E ⟶ A) (isoA₂ : E ⟶ A₂)
    (desc : F0.obj A ⟶ A₂) (cA : Fmap.obj A ⟶ T) (cA₂ : Fmap.obj A₂ ⟶ T)
    (hdesc : F0.map isoA ≫ desc = I.hom.app E ≫ isoA₂)
    (heq : Fmap.map desc ≫ cA₂ = Fmap.map (I.hom.app A) ≫ cA)
    (hnat : I.hom.app E ≫ isoA = F0.map isoA ≫ I.hom.app A) :
    Fmap.map (q ≫ isoA) ≫ cA = Fmap.map (q ≫ isoA₂) ≫ cA₂ := by
  haveI : IsIso (Fmap.map (I.hom.app E)) := inferInstance
  haveI : Epi (Fmap.map (I.hom.app E)) := inferInstance
  have hcancel : Fmap.map isoA ≫ cA = Fmap.map isoA₂ ≫ cA₂ := by
    apply (cancel_epi (Fmap.map (I.hom.app E))).mp
    calc Fmap.map (I.hom.app E) ≫ (Fmap.map isoA ≫ cA)
        = (Fmap.map (I.hom.app E) ≫ Fmap.map isoA) ≫ cA := by simp only [Category.assoc]
      _ = (Fmap.map (F0.map isoA) ≫ Fmap.map (I.hom.app A)) ≫ cA := by
            rw [← Fmap.map_comp, hnat, Fmap.map_comp]
      _ = Fmap.map (F0.map isoA) ≫ (Fmap.map (I.hom.app A) ≫ cA) := by
            simp only [Category.assoc]
      _ = Fmap.map (F0.map isoA) ≫ (Fmap.map desc ≫ cA₂) := by rw [← heq]
      _ = (Fmap.map (F0.map isoA) ≫ Fmap.map desc) ≫ cA₂ := by simp only [Category.assoc]
      _ = Fmap.map (I.hom.app E) ≫ (Fmap.map isoA₂ ≫ cA₂) := by
            rw [← Fmap.map_comp, hdesc, Fmap.map_comp]
            simp only [Category.assoc]
  calc Fmap.map (q ≫ isoA) ≫ cA
      = (Fmap.map q ≫ Fmap.map isoA) ≫ cA := by rw [Fmap.map_comp]
    _ = Fmap.map q ≫ (Fmap.map isoA ≫ cA) := by simp only [Category.assoc]
    _ = Fmap.map q ≫ (Fmap.map isoA₂ ≫ cA₂) := by rw [hcancel]
    _ = (Fmap.map q ≫ Fmap.map isoA₂) ≫ cA₂ := by simp only [Category.assoc]
    _ = Fmap.map (q ≫ isoA₂) ≫ cA₂ := by rw [Fmap.map_comp]

theorem sqDifferentialPart2Gen {X S U C : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : U.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {h : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {F : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (eF : F ≫ f ≅ p' ≫ h)
    (A A₂ : RelativeDmCotangentPresentation f) (A₂' : RelativeDmCotangentPresentation p')
    [IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (inducedEtaleRingedToposMorphism f hS hX).structureMap).choose)] :
    (dmStackDerivedPullback F hX hU).map
        (inv (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (inducedEtaleRingedToposMorphism f hS hX).structureMap).choose) ≫
          (dmCotangentPresentationIso hX hS f A).hom) ≫
        (RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A A₂').val =
    (dmStackDerivedPullback F hX hU).map
        (inv (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (inducedEtaleRingedToposMorphism f hS hX).structureMap).choose) ≫
          (dmCotangentPresentationIso hX hS f A₂).hom) ≫
        (RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A₂ A₂').val := by
  let Fmap := dmStackDerivedPullback F hX hU
  let F0 := dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX
  let I := dmDerivedPullbackIdentityIso X hX
  let E := dmEtaleCotangentComplex f hX hS
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
    (inducedEtaleRingedToposMorphism f hS hX).structureMap).choose
  let isoA := dmCotangentPresentationIso hX hS f A
  let isoA₂ := dmCotangentPresentationIso hX hS f A₂
  let desc := RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack f f
    (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
    ((Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm) A A₂
  let cA := RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A A₂'
  let cA₂ := RelativeDmCotangentDescent hX hU hS.isAlgebraicStack hC f p' F h eF A₂ A₂'
  have hdesc : F0.map isoA.hom ≫ desc.val = I.hom.app E ≫ isoA₂.hom :=
    sqPresentationIsoNaturalityGen hX hS A A₂
  have heq : Fmap.map desc.val ≫ cA₂.val = Fmap.map (I.hom.app _) ≫ cA.val :=
    sqEqAGen hX hS hU hC eF A A₂ A₂'
  have hnat : I.hom.app E ≫ isoA.hom = F0.map isoA.hom ≫ I.hom.app _ := by
    have hraw := I.hom.naturality isoA.hom
    simp only [Functor.id_map] at hraw
    exact hraw.symm
  exact sqDifferentialPart2Abstract Fmap F0 I (inv α) isoA.hom isoA₂.hom desc.val cA.val cA₂.val
    hdesc heq hnat



theorem sqDifferentialEqAbstract {C : Type*} [Category C]
    {X Y Z W V U U₂ : C} {β : X ⟶ Y} {sb : Y ⟶ Z} {sb₂ : Y ⟶ V}
    {K : Z ⟶ W} {d : W ⟶ V} {Mb : X ⟶ U} {db : U ⟶ Z} {db₂ : U ⟶ V}
    {Mb₂ : X ⟶ U₂} {db₂' : U₂ ⟶ V}
    (hβ : IsIso β) (hb : β ≫ sb = Mb ≫ db)
    (hkey : db ≫ K ≫ d = db₂)
    (hgoal : Mb ≫ db₂ = Mb₂ ≫ db₂')
    (hb₂ : β ≫ sb₂ = Mb₂ ≫ db₂') :
    sb ≫ K ≫ d = sb₂ := by
  haveI := hβ
  apply (cancel_epi β).mp
  calc β ≫ (sb ≫ (K ≫ d))
      = (β ≫ sb) ≫ (K ≫ d) := (Category.assoc β sb (K ≫ d)).symm
    _ = (Mb ≫ db) ≫ (K ≫ d) := by rw [hb]
    _ = Mb ≫ (db ≫ (K ≫ d)) := Category.assoc Mb db (K ≫ d)
    _ = Mb ≫ db₂ := by rw [hkey]
    _ = Mb₂ ≫ db₂' := hgoal
    _ = β ≫ sb₂ := hb₂.symm

theorem sqDifferentialIndependence (Y : SmoothProjectiveComplexVariety) (hY : IsDeligneMumford (schemeStack Y.scheme)) (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ)))) {U C : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C) (p' : StackInGroupoids.Hom U C) (hp' : IsRepresentableWith (fun _ _ _ => True) p') (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ)))) (F : StackInGroupoids.Hom U (schemeStack Y.scheme)) (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)) (F.vcomp (schemeStackMap Y.structureMap)) (p'.vcomp h)) : ∀ (b b₂ : SmoothAtlas (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
    (a' a₂' : SmoothAtlas C.toSchPseudofunctor),
    (smoothTargetRelativeDifferential Y.structureMap hY hS b hU hC p' hp' a'
      h F eF).val ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC
          a').cotangentObject hU hC) ≫
      (RelativeDmCotangentDescent hU hU hC hC p' p'
        (𝟙 U.toSchPseudofunctor) (𝟙 C.toSchPseudofunctor)
        ((Pseudofunctor.StrongTrans.leftUnitor p') ≪≫
          (Pseudofunctor.StrongTrans.rightUnitor p').symm)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a')
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a₂')).val =
    (smoothTargetRelativeDifferential Y.structureMap hY hS b₂ hU hC p' hp' a₂'
      h F eF).val := by
  intro b b₂ a' a₂'
  haveI : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap))
          hS hY).structureMap).choose) :=
    (smoothEtaleCotangentComparison Y.structureMap hY hS).1
  haveI hβ : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hU) 0
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap))
          hS hY).structureMap).1)) :=
    ((smoothEtaleCotangentComparison Y.structureMap hY hS).2.2 hU F).1
  have hkey := sqKeyCgenRight hY hU hS.isAlgebraicStack hC
    (f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap)) (f' := p')
    (g := F) (h := h) (e := eF) (RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap)) hY hS.isAlgebraicStack b) (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a') (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a₂')
  have hb := smoothTargetRelativeDifferential_value Y.structureMap hY hS b hU hC p' hp' a' h F eF
  have hb₂ := smoothTargetRelativeDifferential_value Y.structureMap hY hS b₂ hU hC p' hp' a₂' h F eF
  have hgoal := sqDifferentialPart2Gen
    (f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap))
    hY hS hU hC eF (RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap)) hY hS.isAlgebraicStack b) (RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Y.structureMap)) hY hS.isAlgebraicStack b₂) (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a₂')
  exact sqDifferentialEqAbstract hβ hb hkey hgoal hb₂



end HodgeAtoms.Stack
