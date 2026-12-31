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
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "ModT(" Y ")" => SheafOfModules (ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor Y)))

/-- The canonical comparisons of conormal terms for nested closed immersions
are exact in the middle after identifying the final term by μ. -/
theorem coneSpecialization_exactTower {U M : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {j : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack (schemeStack S))
    (h : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (closed : HodgeAtoms.Stack.IsClosedImmersion h)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation j)
    (I : RelativeDmCotangentPresentation h)
    {L : ModT(M)} {J K N : ModT(U)}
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
       modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)).inv.app J ≫ b) :
    ∃ w : i ≫ q = 0, (ShortComplex.mk i q w).Exact := by
  obtain ⟨β, δ, ht, hβ⟩ := coneSpecialization_canonicalTriangle hU hM hS h closed e A D I
  have hid := (relativeDmCotangent_pasting hU hU hU hS hS hS (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    (λ_ j ≪≫ (ρ_ j).symm) (λ_ j ≪≫ (ρ_ j).symm) D D D).1
  rw [hid] at hβ
  rw [← hβ] at hb
  have hright := coneSpecialization_identityProjection hU cd ci β b q μ hb hq
  exact coneSpecialization_exactTruncation.{0} (inducedEtaleRingedToposMorphism h hM hU)
      ca cd ci (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) e A D).val β δ ht i q μ hi hright

end HodgeAtoms
