module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.exact_iq
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.id_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "ModT(" Y ")" => SheafOfModules (ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor Y)))

theorem coneSpecialization_chooseProjection {U M : StackInGroupoids.{0}} {S : Scheme.{0}}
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
    {r : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} (hr : r = 𝟙 _)
    {f : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor} (hf : f = 𝟙 _)
    (e : h ≫ p ≅ j ≫ r) (e' : f ≫ j ≅ h ≫ p)
    (i : (modulePullback _ _ (inducedEtaleRingedToposMorphism h hM hU)).obj L ⟶ J)
    (b : (modulePullback _ _ (inducedEtaleRingedToposMorphism f hU hU)).obj J ⟶ N)
    (μ : K ⟶ N) [IsIso μ]
    (hi : (RelativeDmCotangentDescent hM hU hS hS p j h r e A D).val ≫ conormalTruncationMap cd =
      (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
      (DerivedCategory.singleFunctor _ (-1)).map i)
    (hb : (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h f p e' D I).val ≫
      conormalTruncationMap ci = (dmStackDerivedPullback f hU hU).map (conormalTruncationMap cd) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hU hU) (-1) J ≫
      (DerivedCategory.singleFunctor _ (-1)).map b)
    (O : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) (a : h ≫ p ≅ j) :
    ∃ (d : J ⟶ (modulePullback _ _ (inducedEtaleRingedToposMorphism f hU hU)).obj J)
      (v : (sectionPairPresheaf f O hU hU).obj (Opposite.op O)),
      (∀ x : J.val.obj (Opposite.op O), d.val.app (Opposite.op O) x =
        etaleSectionPullbackPub f hU hU J O O v x) ∧
      ∃ (q : J ⟶ K), q ≫ μ = d ≫ b ∧ ∃ w : i ≫ q = 0, (ShortComplex.mk i q w).Exact ∧
        (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) (a ≪≫ (ρ_ j).symm) A D).val ≫ conormalTruncationMap cd =
          (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
          ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
          (DerivedCategory.singleFunctor _ (-1)).map i ∧
        ∃ b' : (modulePullback _ _ (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU)).obj J ⟶ N,
        (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p (λ_ j ≪≫ a.symm) D I).val ≫
          conormalTruncationMap ci = (dmStackDerivedPullback (𝟙 U.toSchPseudofunctor) hU hU).map (conormalTruncationMap cd) ≫
          ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU) (-1) J ≫
          (DerivedCategory.singleFunctor _ (-1)).map b' ∧
        q ≫ μ = (modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
          modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)).inv.app J ≫ b' := by
  subst r
  subst f
  have he : e = a ≪≫ (ρ_ j).symm := by
    apply Iso.ext
    ext V x
    exact schemeStack_hom_subsingleton V _ _ _ _
  have he' : e' = λ_ j ≪≫ a.symm := by
    apply Iso.ext
    ext V x
    exact schemeStack_hom_subsingleton V _ _ _ _
  subst e
  subst e'
  let m := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
    modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)
  refine (coneSpecialization_idPointPair hU _ O (etaleRingedToposIdentityIso U hU)).elim fun v hv => ?_
  let d := m.inv.app J
  let q := (d ≫ b) ≫ inv μ
  have hq : q ≫ μ = d ≫ b := by simp [q]
  obtain ⟨w,hw⟩ := coneSpecialization_exactIQ hU hM hS h closed A D I ca cd ci
    (r := 𝟙 _) rfl (f := 𝟙 _) rfl (a ≪≫ (ρ_ j).symm) (λ_ j ≪≫ a.symm) i b q μ hi hb
    (hq.trans (congrArg (fun t => t ≫ b) (Category.comp_id d).symm))
  exact ⟨d, v, hv J, q, hq, w, hw, hi, b, hb, hq⟩
end HodgeAtoms
