module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_bundle_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option profiler true in
/-- Naturality of the pointwise twist isomorphism along a test-object arrow. -/
theorem stackProjectiveBundleTwistPointIso_map {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).map a ≫
        (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom =
      (stackProjectiveBundleTwistPointIso Y hY F hF L hL x').hom ≫
        (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).map a := by
  intro FL hFL
  have hkey := dualTensorIso_pullback_square a.base
    (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x)
    (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x')
    (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale FL)
      (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) a)
    (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a)
    (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale L)
      (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a)
    (stackProjectiveBundleTestModuleTensorIso_trans Y hY F hF L hL a)
  have hinv2 : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂)
      (i₁ : IsIso f₁) (i₂ : IsIso f₂), @CategoryTheory.inv _ _ _ _ f₁ i₁ =
        @CategoryTheory.inv _ _ _ _ f₂ i₂ := by
    intro A B f₁ f₂ hf i₁ i₂
    subst hf
    exact (@IsIso.eq_inv_of_hom_inv_id _ _ _ _ _ i₁ _ (@IsIso.hom_inv_id _ _ _ _ _ i₂)).symm
  rw [stackProjectiveBundleTwistPointIso_eq_scheme, schemeTensorTwistPointIso_hom,
    stackProjectiveBundleTwistPointIso_eq_scheme, schemeTensorTwistPointIso_hom]
  erw [Category.assoc]
  convert twistPoint_pullback_square a.base
    (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x)).dual.obj
    (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        (projectiveBundlePoint x)).dual.obj
    ⟨(projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
        (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
        (projectiveBundlePoint x)).dual.obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
          (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
          (projectiveBundlePoint x)).dual).mpr
        (fun t => by
          rw [FiniteLocallyFreeSheaf.rank_dual_apply]
          exact (congrArg (fun r : LocallyConstant x.base ℕ => r t)
            (FiniteLocallyFreeSheaf.rank_eq_of_iso
              (E := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x)) (F := L.pullback x)
              ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
                (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)))).trans
            (hL x t))⟩
    (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x')).dual.obj
    (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        (projectiveBundlePoint x')).dual.obj
    ⟨(projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
        (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
        (projectiveBundlePoint x')).dual.obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
          (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
          (projectiveBundlePoint x')).dual).mpr
        (fun t => by
          rw [FiniteLocallyFreeSheaf.rank_dual_apply]
          exact (congrArg (fun r : LocallyConstant x'.base ℕ => r t)
            (FiniteLocallyFreeSheaf.rank_eq_of_iso
              (E := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x')) (F := L.pullback x')
              ((Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
                (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x')))).trans
            (hL x' t))⟩
    ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x).op).symm ≪≫
            finiteLocallyFree_dualTensorIso
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
                (projectiveBundlePoint x))
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint x)).dual
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
            (projectiveBundlePoint x)).dual).symm)
    ((Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x').op).symm ≪≫
            finiteLocallyFree_dualTensorIso
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
                (projectiveBundlePoint x'))
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x'))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x'.base).ι
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint x')).dual
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
            (projectiveBundlePoint x')).dual).symm)
    (projectiveBundleTestDualIso hY (stackFiniteLocallyFree_toEtale FL)
      (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) a).hom
    (projectiveBundleTestDualIso hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a)
    (projectiveBundleTestDualIso hY (stackFiniteLocallyFree_toEtale L)
      (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a)
    ?_ ?_ ?_ using 3
  · rfl
  · rfl
  · apply heq_of_eq
    congr 1
    all_goals first
      | rfl
      | (apply hinv2; congr 1; exact pullbackId_app_trans_hom _)
  · apply heq_of_eq
    congr 1
    all_goals first
      | rfl
      | (apply hinv2; congr 1; exact pullbackId_app_trans_hom _)
  · exact hkey
  · exact (projectiveBundleMap_ofIso_isPullback (𝟙 x.base) (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x)).dual.obj ((projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        (projectiveBundlePoint x)).dual.obj ⊗ (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
        (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
        (projectiveBundlePoint x)).dual.obj)
      ((Scheme.Modules.pullbackId x.base).app (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x)).dual.obj ≪≫ ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x).op).symm ≪≫
            finiteLocallyFree_dualTensorIso
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
                (projectiveBundlePoint x))
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint x)).dual
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
            (projectiveBundlePoint x)).dual).symm))).isIso_fst_of_isIso
      ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  · exact (projectiveBundleMap_ofIso_isPullback (𝟙 x'.base) (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x')).dual.obj ((projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        (projectiveBundlePoint x')).dual.obj ⊗ (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
        (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
        (projectiveBundlePoint x')).dual.obj)
      ((Scheme.Modules.pullbackId x'.base).app (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)
        (projectiveBundlePoint x')).dual.obj ≪≫ ((Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x').op).symm ≪≫
            finiteLocallyFree_dualTensorIso
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
                (projectiveBundlePoint x'))
              (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
                (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
                (projectiveBundlePoint x'))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x'.base).ι
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint x')).dual
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
            (projectiveBundlePoint x')).dual).symm))).isIso_fst_of_isIso
      ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩

end HodgeAtoms.Stack
