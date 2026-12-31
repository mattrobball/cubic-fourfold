module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_conormal_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_conormal_end_square_kernel
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

-- Match the sheafification instance used to state chartConormalMate_top.
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

theorem coneSpecialization_projectionMate {U P V T : Scheme.{0}} {j : U ⟶ P} {j' : V ⟶ T}
    {f : V ⟶ U} {r : T ⟶ P} [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion j'] (comm : j' ≫ r = f ≫ j) :
  letI hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  letI hP : IsDeligneMumford (schemeStack P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
  letI hU₂ : IsDeligneMumford (schemeStack V) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
  letI hP₂ : IsDeligneMumford (schemeStack T) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
  letI G := inducedEtaleRingedToposMorphism (schemeStackMap f) hU hU₂
  letI H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M : Mod((schemeStack U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback j).obj j.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap j))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (M₂ : Mod((schemeStack V).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} V.ringCatSheaf.obj ((Scheme.Modules.pullback j').obj j'.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf V M₂)
    (I₂ : RelativeDmCotangentPresentation (schemeStackMap j'))
    (closed₂ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₂.cotangentObject hU₂ hP₂.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧),
    isChartConormalEnd j I M modelM closed →
    isChartConormalEnd j' I₂ M₂ modelM₂ closed₂ →
    ∃ (c : H.obj M ⟶ M₂)
    (a : (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from schemeStackMap f) ≫
        (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap j) ≅
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from schemeStackMap j') ≫
        (show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap r)),
    (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack (schemeStackMap j)
      (schemeStackMap j') (schemeStackMap f) (schemeStackMap r) a I I₂).val ≫ conormalTruncationMap closed₂ =
    (dmStackDerivedPullback (schemeStackMap f) hU hU₂).map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison G (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map c ∧
    letI m := (Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M M₂ c
    ∀ (O : P.Opens) (x : Γ(j.ker.sheaf, O)) (x' : Γ(j'.ker.sheaf, r ⁻¹ᵁ O)),
      Scheme.Modules.Hom.app j'.ker.sheafι (r ⁻¹ᵁ O) x' =
        r.app O (Scheme.Modules.Hom.app j.ker.sheafι O x) →
      HEq (modelM₂.hom.app (op (j' ⁻¹ᵁ (r ⁻¹ᵁ O))) (ULift.up (j'.pullbackSections j'.ker.sheaf (r ⁻¹ᵁ O) x')))
        (chartMateSection f m (j ⁻¹ᵁ O)
          (modelM.hom.app (op (j ⁻¹ᵁ O)) (ULift.up (j.pullbackSections j.ker.sheaf O x)))) := by
  refine fun M model I closed M₂ model₂ I₂ closed₂ h₁ h₂ => ?_
  obtain ⟨rP,k,m,c,t,hE,hk,hm,hpb,hT,hcl⟩ :=
    (isChartConormalEnd_iff j I M model closed).mp h₁
  obtain ⟨rP₂,k₂,m₂,c₂,t₂,hE₂,hk₂,hm₂,hpb₂,hT₂,hcl₂⟩ :=
    (isChartConormalEnd_iff j' I₂ M₂ model₂ closed₂).mp h₂
  let a := @eqToIso ((schemeStack V).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    Pseudofunctor.StrongTrans.homCategory _ _ (((schemeStackMap_comp_eq f j).symm.trans
    (congrArg (fun f => schemeStackMap f) comm.symm)).trans
    (schemeStackMap_comp_eq j' r))
  obtain ⟨b,hb,hd⟩ := exists_conormalEnd_baseChange_kernel (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)).isAlgebraicStack
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)).isAlgebraicStack I I₂ a closed closed₂ c c₂ t t₂ hT hT₂ hcl hcl₂
  refine ⟨(Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))).map c.inv ≫ b ≫ c₂.hom, a, hd, ?_⟩
  have hg := chartConormalMate_generators comm model model₂
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap j)
      (schemeStackMap f) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))).trans
      ((etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)) a).trans
        (etaleRingedToposCompositionIso (schemeStackMap r) (schemeStackMap j') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))))
    rP k m c hE hk hm hpb rP₂ k₂ m₂ c₂ hE₂ hk₂ hm₂ hpb₂ b hb
  exact hg

end HodgeAtoms.Stack
