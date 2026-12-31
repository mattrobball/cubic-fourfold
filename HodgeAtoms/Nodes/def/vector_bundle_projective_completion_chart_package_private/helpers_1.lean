module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_natural
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)



































/-- The graph sections are compatible with the projective-bundle base-change maps: along the
image `a : x' ⟶ x` in `X` of a morphism `f : v' ⟶ v` of test points of `V`, the graph section at
`v'` followed by the test map `P_{x'}(E ⊕ 𝒪) ⟶ P_x(E ⊕ 𝒪)` equals `a` followed by the graph
section at `v`. -/
@[blueprint "projectiveCompletionGraphSection_testMap"]
theorem projectiveCompletionGraphSection_testMap
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (projectiveCompletionGraphSection X hX E hE bundle v').1 ≫
        projectiveBundleTestMap hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE))
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f) =
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base ≫
        (projectiveCompletionGraphSection X hX E hE bundle v).1 := by
  let F_et := stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  let a := (Pseudofunctor.CoGrothendieck.map bundle.proj).map f
  let x' := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let DT := (projectiveBundleTestDual hX F_et hF_et x).obj
  let DT' := (projectiveBundleTestDual hX F_et hF_et x').obj
  let OD := (dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base))).obj
  let OD' := (dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj (InvertibleSheaf.trivial v'.base))).obj
  let χL := (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app DT ≫
    (Scheme.Modules.pullback (𝟙 v'.base)).map
      (projectiveBundleTestDualIso hX F_et hF_et a).hom ≫
    projectiveCompletionGraphQuot X hX E hE bundle v'
  let χR := (Scheme.Modules.pullbackComp a.base (𝟙 v.base)).inv.app DT ≫
    (Scheme.Modules.pullback a.base).map
      (projectiveCompletionGraphQuot X hX E hE bundle v) ≫
    (trivialDualPullbackIso a.base).hom
  let LHS' := (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app DT ≫ χL
  let RHS' := (Scheme.Modules.pullbackCongr (Category.comp_id a.base)).inv.app DT ≫ χR
  haveI : DT.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hX F_et hF_et x
  haveI : DT'.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hX F_et hF_et x'
  haveI : OD.IsQuasicoherent := (dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base))).property
  haveI : OD'.IsQuasicoherent := (dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
  haveI : ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
      (InvertibleSheaf.trivial v.base)).dual.obj.IsQuasicoherent :=
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
      (InvertibleSheaf.trivial v.base))).property
  haveI : ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base)).dual.obj.IsQuasicoherent :=
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
  have hπMap : ∀ {T' T : Scheme.{u}} (g : T' ⟶ T) (A : T.Modules) (B : T'.Modules)
      [A.IsQuasicoherent] [B.IsQuasicoherent] (ψ : (Scheme.Modules.pullback g).obj A ⟶ B)
      [Epi ψ],
      Scheme.Modules.projectiveBundleMap g A B ψ ≫ A.projectiveBundleπ =
        B.projectiveBundleπ ≫ g := by
    intro T' T g A B _ _ ψ _
    have hChoose : ∀ {Q : (B.projectiveBundle ⟶ A.projectiveBundle) → Prop}
        (h : ∃ k, (k ≫ A.projectiveBundleπ = B.projectiveBundleπ ≫ g) ∧ Q k),
        Classical.choose h ≫ A.projectiveBundleπ = B.projectiveBundleπ ≫ g :=
      fun h => (Classical.choose_spec h).1
    unfold Scheme.Modules.projectiveBundleMap
    dsimp
    exact hChoose _
  have hsec' : (projectiveCompletionGraphSection X hX E hE bundle v').1 =
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v'.base OD'
          (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
            (InvertibleSheaf.trivial v'.base))).property)
        (projectiveBundleπ_trivialDual_isIso v'.base) ≫
      @Scheme.Modules.projectiveBundleMap.{u} v'.base v'.base (𝟙 v'.base) DT' OD'
        (dualQuasicoherent (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint x'))).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property
        (projectiveCompletionGraphQuot X hX E hE bundle v')
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v') := rfl
  have hsec : (projectiveCompletionGraphSection X hX E hE bundle v).1 =
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base OD
          (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
            (InvertibleSheaf.trivial v.base))).property)
        (projectiveBundleπ_trivialDual_isIso v.base) ≫
      @Scheme.Modules.projectiveBundleMap.{u} v.base v.base (𝟙 v.base) DT OD
        (dualQuasicoherent (projectiveBundleTestModule hX F_et hF_et
          (projectiveBundlePoint x))).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property
        (projectiveCompletionGraphQuot X hX E hE bundle v)
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v) := rfl
  have htest : projectiveBundleTestMap hX F_et hF_et a =
      @Scheme.Modules.projectiveBundleMap.{u} v.base v'.base a.base DT DT'
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x')
        (projectiveBundleTestDualIso hX F_et hF_et a).hom
        (IsIso.epi_of_iso (projectiveBundleTestDualIso hX F_et hF_et a).hom) := rfl
  haveI : Epi (projectiveCompletionGraphQuot X hX E hE bundle v') :=
    projectiveCompletionGraphQuot_epi X hX E hE bundle v'
  haveI : Epi (projectiveCompletionGraphQuot X hX E hE bundle v) :=
    projectiveCompletionGraphQuot_epi X hX E hE bundle v
  haveI : Epi (projectiveBundleTestDualIso hX F_et hF_et a).hom := IsIso.epi_of_iso _
  haveI : IsIso ((Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app DT) :=
    NatIso.inv_app_isIso _ _
  have hIsoMap : IsIso ((Scheme.Modules.pullback (𝟙 v'.base)).map
      (projectiveBundleTestDualIso hX F_et hF_et a).hom) :=
    ((Scheme.Modules.pullback (𝟙 v'.base)).mapIso
      (projectiveBundleTestDualIso hX F_et hF_et a)).isIso_hom
  haveI : Epi χL := by
    show Epi ((Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app DT ≫
      (Scheme.Modules.pullback (𝟙 v'.base)).map
        (projectiveBundleTestDualIso hX F_et hF_et a).hom ≫
      projectiveCompletionGraphQuot X hX E hE bundle v')
    exact epi_comp' (IsIso.epi_of_iso _)
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ hIsoMap)
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v'))
  have hB := projectiveCompletionGraphQuot_natural X hX E hE bundle f
  haveI : IsIso ((Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app DT) :=
    NatIso.inv_app_isIso _ _
  haveI : Epi LHS' := by
    show Epi ((Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app DT ≫ χL)
    exact epi_comp' (IsIso.epi_of_iso _) (inferInstanceAs (Epi χL))
  haveI : Epi RHS' := (congrArg Epi hB).mp inferInstanceAs (Epi LHS')
  haveI : Epi χR := by
    have h : Epi ((Scheme.Modules.pullbackCongr (Category.comp_id a.base)).hom.app DT ≫ RHS') :=
      epi_comp' (IsIso.epi_of_iso _) inferInstance
    have heq : (Scheme.Modules.pullbackCongr (Category.comp_id a.base)).hom.app DT ≫ RHS' =
        χR :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ χR)
          (Iso.hom_inv_id_app (Scheme.Modules.pullbackCongr (Category.comp_id a.base)) DT)).trans
          (Category.id_comp χR))
    rwa [heq] at h
  haveI : IsIso (trivialDualPullbackIso a.base).hom :=
    (trivialDualPullbackIso a.base).isIso_hom
  haveI : Epi (trivialDualPullbackIso a.base).hom := IsIso.epi_of_iso _
  have hcompL := @HodgeAtoms.projectiveBundleMap_comp_pullback_universe _ _ _ (𝟙 v'.base) a.base
    DT DT' OD' (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
    (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x')
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
    (projectiveBundleTestDualIso hX F_et hF_et a).hom
    (projectiveCompletionGraphQuot X hX E hE bundle v')
    (@IsIso.epi_of_iso _ _ _ _ _ (projectiveBundleTestDualIso hX F_et hF_et a).isIso_hom)
    (projectiveCompletionGraphQuot_epi X hX E hE bundle v')
    (inferInstanceAs (Epi χL))
  have hcompR := @HodgeAtoms.projectiveBundleMap_comp_pullback_universe _ _ _ a.base (𝟙 v.base)
    DT OD OD' (dualQuasicoherent (projectiveBundleTestModule hX F_et hF_et
      (projectiveBundlePoint x))).property
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
      (InvertibleSheaf.trivial v.base))).property
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
    (projectiveCompletionGraphQuot X hX E hE bundle v)
    (trivialDualPullbackIso a.base).hom
    (projectiveCompletionGraphQuot_epi X hX E hE bundle v)
    (inferInstanceAs (Epi (trivialDualPullbackIso a.base).hom))
    (inferInstanceAs (Epi χR))
  have hφL : (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).hom.app DT ≫ LHS' =
      χL :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ χL)
        (Iso.hom_inv_id_app (Scheme.Modules.pullbackCongr (Category.id_comp a.base)) DT)).trans
        (Category.id_comp χL))
  have hφR : (Scheme.Modules.pullbackCongr (Category.comp_id a.base)).hom.app DT ≫ RHS' =
      χR :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ χR)
        (Iso.hom_inv_id_app (Scheme.Modules.pullbackCongr (Category.comp_id a.base)) DT)).trans
        (Category.id_comp χR))
  have hcongrL := @HodgeAtoms.projectiveBundleMap_congr_pullback_universe _ _ _ _
    (Category.id_comp a.base) DT OD' (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
    LHS' χL (inferInstanceAs (Epi LHS')) (inferInstanceAs (Epi χL)) hφL
  have hcongrR := @HodgeAtoms.projectiveBundleMap_congr_pullback_universe _ _ _ _
    (Category.comp_id a.base) DT OD' (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
      (InvertibleSheaf.trivial v'.base))).property
    RHS' χR (inferInstanceAs (Epi RHS')) (inferInstanceAs (Epi χR)) hφR
  have hLR : @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base DT OD'
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property
        LHS' (inferInstanceAs (Epi LHS')) =
      @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base DT OD'
        (projectiveBundleTestDual_quasiCoherent hX F_et hF_et x)
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property
        RHS' (inferInstanceAs (Epi RHS')) := by
    have hLR' : LHS' = RHS' := hB
    simp only [hLR']
  let invπ' := @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v'.base OD'
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
        (InvertibleSheaf.trivial v'.base))).property)
    (projectiveBundleπ_trivialDual_isIso v'.base)
  have hω : invπ' ≫ @Scheme.Modules.projectiveBundleMap.{u} _ _ a.base OD OD'
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property
        (trivialDualPullbackIso a.base).hom
        (inferInstanceAs (Epi (trivialDualPullbackIso a.base).hom)) =
    a.base ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base OD
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property)
      (projectiveBundleπ_trivialDual_isIso v.base) := by
    haveI : IsIso (@Scheme.Modules.projectiveBundleπ v.base OD
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property) :=
      projectiveBundleπ_trivialDual_isIso v.base
    haveI : IsIso (@Scheme.Modules.projectiveBundleπ v'.base OD'
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property) :=
      projectiveBundleπ_trivialDual_isIso v'.base
    have hIsoOD : IsIso (@Scheme.Modules.projectiveBundleπ v.base OD
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property) :=
      projectiveBundleπ_trivialDual_isIso v.base
    have hIsoOD' : IsIso (@Scheme.Modules.projectiveBundleπ v'.base OD'
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property) :=
      projectiveBundleπ_trivialDual_isIso v'.base
    apply (cancel_mono (@Scheme.Modules.projectiveBundleπ v.base OD
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
        (InvertibleSheaf.trivial v.base))).property)).mp
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m => invπ' ≫ m)
      (@hπMap _ _ a.base OD OD'
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
          (InvertibleSheaf.trivial v.base))).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property
        (trivialDualPullbackIso a.base).hom
        (inferInstanceAs (Epi (trivialDualPullbackIso a.base).hom)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ a.base)
      (@IsIso.inv_hom_id _ _ _ _ (@Scheme.Modules.projectiveBundleπ v'.base OD'
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v'.base).obj
          (InvertibleSheaf.trivial v'.base))).property) hIsoOD')).trans ?_
    refine (Category.id_comp _).trans ?_
    exact ((Category.assoc _ _ _).trans
      ((congrArg (a.base ≫ ·)
        (@IsIso.inv_hom_id _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base OD
          (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
            (InvertibleSheaf.trivial v.base))).property) hIsoOD)).trans
        (Category.comp_id _))).symm
  refine (congrArg₂ (· ≫ ·) hsec' htest).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m => invπ' ≫ m) hcompL).trans ?_
  refine (congrArg (fun m => invπ' ≫ m) hcongrL.symm).trans ?_
  refine (congrArg (fun m => invπ' ≫ m) hLR).trans ?_
  refine (congrArg (fun m => invπ' ≫ m) hcongrR).trans ?_
  refine (congrArg (fun m => invπ' ≫ m) hcompR.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ @Scheme.Modules.projectiveBundleMap.{u} _ _ (𝟙 v.base) DT OD
    (dualQuasicoherent (projectiveBundleTestModule hX F_et hF_et
      (projectiveBundlePoint x))).property
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree v.base).obj
      (InvertibleSheaf.trivial v.base))).property
    (projectiveCompletionGraphQuot X hX E hE bundle v)
    (projectiveCompletionGraphQuot_epi X hX E hE bundle v)) hω).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (a.base ≫ ·) hsec.symm

















end ProjectiveCompletionData

end HodgeAtoms.Stack
