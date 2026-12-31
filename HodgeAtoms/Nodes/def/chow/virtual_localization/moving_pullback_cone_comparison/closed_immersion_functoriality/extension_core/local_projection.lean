module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.canonical_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.exact_truncation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_projection
public section
open CochainComplex DerivedCategory
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

/-- The comparison with the single complexes of the conormal modules
can be chosen coherent and over the prescribed projection. -/
theorem coneSpecialization_localProjection {U M : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {j : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack (schemeStack S))
    (h : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation j)
    (I : RelativeDmCotangentPresentation h)
    {L : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))} {J K N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))}
    (ca : (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hM hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)
    (cd : (DerivedCategory.TStructure.t.truncGE (-1)).obj (D.cotangentObject hU hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj J)⟦(1 : ℤ)⟧)
    (ci : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hM.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (e : h ≫ p ≅ j ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (i : (modulePullback _ _ (inducedEtaleRingedToposMorphism h hM hU)).obj L ⟶ J)
    (b : (modulePullback _ _ (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU)).obj J ⟶ N)
    (q : J ⟶ K) (μ : K ⟶ N) [IsIso μ]
    (hi : (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) e A D).val ≫ conormalTruncationMap cd =
      (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
      (DerivedCategory.singleFunctor _ (-1)).map i)
    (hb : (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p (λ_ j ≪≫ (ρ_ j).symm ≪≫ e.symm) D I).val ≫
      conormalTruncationMap ci = (dmStackDerivedPullback (𝟙 U.toSchPseudofunctor) hU hU).map (conormalTruncationMap cd) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU) (-1) J ≫
      (DerivedCategory.singleFunctor _ (-1)).map b)
    (hq : q ≫ μ =
      (modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
       modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)).inv.app J ≫ b)

    {X Y : CochainComplex (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ} (l : X ⟶ Y) [(Q.obj X).IsLE (-1)]
    (x : Q.obj X ≅ (dmStackDerivedPullback h hM hU).obj (A.cotangentObject hM hS))
    (y : Q.obj Y ≅ D.cotangentObject hU hS)
    (π : Q.obj (mappingCone l) ⟶ I.cotangentObject hU hM.isAlgebraicStack)
    (hl : Q.map l ≫ y.hom = x.hom ≫
      (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) e A D).val)
    (hr : Q.map (mappingCone.inr l) ≫ π = y.hom ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app (D.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p
        (λ_ j ≪≫ (ρ_ j).symm ≪≫ e.symm) D I).val) :
    let T := CochainComplex.singleFunctor (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)
    let t := (singleFunctorIsoCompQ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)).hom
    ∀ (w : T.map i ≫ T.map q = 0), ∃ c, CoherentConeMap l (T.map i)
      (x.hom ≫ (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
        ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
        t.app _) (y.hom ≫ conormalTruncationMap cd ≫ t.app J) c ∧
      c ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk (T.map i) (T.map q) w)) =
        π ≫ conormalTruncationMap ci ≫ (DerivedCategory.singleFunctor _ (-1)).map (inv μ) ≫
          t.app K := by
  intro T t w
  let β := (dmDerivedPullbackIdentityIso U hU).inv.app (D.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p
        (λ_ j ≪≫ (ρ_ j).symm ≪≫ e.symm) D I).val
  have hβ := coneSpecialization_identityProjection hU cd ci β b q μ (by
    unfold β
    rw [Iso.hom_inv_id_app_assoc]
    exact hb) hq
  let F := DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)
  have hn {V V' : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))} (a : V ⟶ V') :
      F.map a ≫ t.app V' = t.app V ≫ Q.map (T.map a) := t.naturality a
  have : (Q.obj (T.obj K)).IsGE (-1) := (isGE_Q_obj_iff _ _).mpr (by
    unfold T
    infer_instance)
  suffices hc : ∃ c, CoherentConeMap l (T.map i)
      (x.hom ≫ (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
        ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
        t.app _) (y.hom ≫ conormalTruncationMap cd ≫ t.app J) c by
    obtain ⟨c,hc⟩ := hc
    refine ⟨c,hc,(coneSpecialization_closedProjection l (T.map i) (T.map q) w _ c _ hc.inr ?_).1⟩
    change Q.map (mappingCone.inr l) ≫ π ≫ _ ≫ F.map (inv μ) ≫ _ = _
    change Q.map (mappingCone.inr l) ≫ π = y.hom ≫ β at hr
    change β ≫ _ = _ ≫ F.map (q ≫ μ) at hβ
    rw [← Category.assoc,hr,Category.assoc,← Category.assoc β,hβ,Category.assoc,
      ← Category.assoc (F.map _),← F.map_comp,Category.assoc,IsIso.hom_inv_id,
      Category.comp_id,hn,Category.assoc,Category.assoc]
  apply CoherentConeMap.exists_of_comm.{1}
  change _ ≫ _ = _ ≫ _ ≫ F.map i at hi
  rw [← Category.assoc,hl,Category.assoc,← Category.assoc _ (conormalTruncationMap cd),hi]
  simp only [Category.assoc]
  refine congrArg (x.hom ≫ ·) (congrArg ((dmStackDerivedPullback h hM hU).map
    (conormalTruncationMap ca) ≫ ·) ?_)
  let z := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L
  exact (Category.assoc z (F.map i) (t.app J)).trans
    ((congrArg (z ≫ ·) (hn i)).trans (Category.assoc z (t.app _) (Q.map (T.map i))).symm)

end HodgeAtoms
