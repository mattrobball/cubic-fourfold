module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_pullback_tensor_naturality
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction
public import StacksFrontier.CategoryTheory.Monoidal.UnitEndomorphism

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison of native test modules for `F ⊗ L` with the tensor product of the native
test modules for `F` and `L`, at a test object. -/
noncomputable def stackProjectiveBundleTestModuleTensorIso {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) (projectiveBundlePoint x) ≅
      projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x) ⊗
        projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
          (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x) :=
  stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY (stackFiniteLocallyFree_tensor F L)
      (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))) x ≪≫
    ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).symm ⊗ᵢ
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x).symm)

/-- The pointwise twist isomorphism of scheme projective bundles at a test object: the
bundle of lines in `F ⊗ L` is identified with the bundle of lines in `F` by tensoring
lines with `L^∨`, through the tensor comparison of native test modules and the scheme
twist isomorphism. -/
noncomputable def stackProjectiveBundleTwistPointIso {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).obj x ≅
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj x :=
  let EFl := projectiveBundleTestModule hY
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
    (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ
      (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ)))) (projectiveBundlePoint x)
  let EF := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)
  let EL := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
    (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)
  let θ : (EFl.dual).obj ≅ (EF.dual ⊗ EL.dual).obj :=
    (Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x).op).symm ≪≫
            finiteLocallyFree_dualTensorIso EF EL) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι EF.dual EL.dual).symm
  let D := (EFl.dual).obj
  let D' := EF.dual.obj ⊗ EL.dual.obj
  let eθ : (Scheme.Modules.pullback (𝟙 x.base)).obj D ≅ D' :=
    (Scheme.Modules.pullbackId x.base).app D ≪≫ θ
  let k := @Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base) D D' _ _ eθ.hom
    (IsIso.epi_of_iso _)
  letI : IsIso k :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 x.base) D D' eθ).isIso_fst_of_isIso
      (inst := ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩)
  let θB : D'.projectiveBundle ≅ D.projectiveBundle := asIso k
  let KL : TauCeti.AlgebraicGeometry.InvertibleSheaf x.base :=
    ⟨EL.dual.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
      (fun t => by
        rw [FiniteLocallyFreeSheaf.rank_dual_apply]
        exact (congrArg (fun r : LocallyConstant x.base ℕ => r t)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := EL) (F := L.pullback x)
            ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)))).trans
          (hL x t))⟩
  letI : EF.dual.obj.IsLocallyFree := EF.dual.property.1
  letI : EF.dual.obj.IsQuasicoherent := inferInstanceAs EF.dual.obj.IsQuasicoherent
  θB.symm ≪≫ schemeProjectiveBundleTwistIso x.base EF.dual.obj KL

/-- The pointwise twist isomorphism lies over the base scheme: composing with the
projective-bundle projection of `F` gives the projection of `F ⊗ L`. -/
theorem stackProjectiveBundleTwistPointIso_over {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom ≫
        (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).app x =
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL)).app x := by
  let EFl := projectiveBundleTestModule hY
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
    (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ
      (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ)))) (projectiveBundlePoint x)
  let EF := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)
  let EL := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
    (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)
  let θ : (EFl.dual).obj ≅ (EF.dual ⊗ EL.dual).obj :=
    (Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x).op).symm ≪≫
            finiteLocallyFree_dualTensorIso EF EL) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι EF.dual EL.dual).symm
  let D := (EFl.dual).obj
  let D' := EF.dual.obj ⊗ EL.dual.obj
  let eθ : (Scheme.Modules.pullback (𝟙 x.base)).obj D ≅ D' :=
    (Scheme.Modules.pullbackId x.base).app D ≪≫ θ
  let k := @Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base) D D' _ _ eθ.hom
    (IsIso.epi_of_iso _)
  letI : IsIso k :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 x.base) D D' eθ).isIso_fst_of_isIso
      (inst := ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩)
  let θB : D'.projectiveBundle ≅ D.projectiveBundle := asIso k
  let KL : TauCeti.AlgebraicGeometry.InvertibleSheaf x.base :=
    ⟨EL.dual.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
      (fun t => by
        rw [FiniteLocallyFreeSheaf.rank_dual_apply]
        exact (congrArg (fun r : LocallyConstant x.base ℕ => r t)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := EL) (F := L.pullback x)
            ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)))).trans
          (hL x t))⟩
  letI : EF.dual.obj.IsLocallyFree := EF.dual.property.1
  letI : EF.dual.obj.IsQuasicoherent := inferInstanceAs EF.dual.obj.IsQuasicoherent
  have hθBπ : θB.hom ≫ D.projectiveBundleπ = D'.projectiveBundleπ :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 x.base) D D' eθ).w.trans (Category.comp_id _)
  have htw : (schemeProjectiveBundleTwistIso x.base EF.dual.obj KL).hom ≫
        (EF.dual.obj).projectiveBundleπ =
      (EF.dual.obj ⊗ EL.dual.obj).projectiveBundleπ :=
    schemeProjectiveBundleTwistIso_hom_π x.base EF.dual.obj KL
  show (θB.symm ≪≫ schemeProjectiveBundleTwistIso x.base EF.dual.obj KL).hom ≫
      (EF.dual.obj).projectiveBundleπ = (EFl.dual).obj.projectiveBundleπ
  calc (θB.symm ≪≫ schemeProjectiveBundleTwistIso x.base EF.dual.obj KL).hom ≫
        (EF.dual.obj).projectiveBundleπ
      = θB.symm.hom ≫ ((schemeProjectiveBundleTwistIso x.base EF.dual.obj KL).hom ≫
          (EF.dual.obj).projectiveBundleπ) := by
        rw [Iso.trans_hom, Category.assoc]
    _ = θB.symm.hom ≫ (EF.dual.obj ⊗ EL.dual.obj).projectiveBundleπ := by
        rw [htw]
    _ = θB.symm.hom ≫ (θB.hom ≫ (EFl.dual).obj.projectiveBundleπ) := by
        rw [hθBπ]
    _ = (EFl.dual).obj.projectiveBundleπ := by
        rw [← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]


/-- The pointwise twist isomorphism at a test object is the general scheme twist
point isomorphism applied to the tensor comparison of native test modules. -/
theorem stackProjectiveBundleTwistPointIso_eq_scheme {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let FL := stackFiniteLocallyFree_tensor F L
    let hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FL.pullback x).rank t = ρ :=
      fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
    stackProjectiveBundleTwistPointIso Y hY F hF L hL x =
      schemeTensorTwistPointIso
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
          (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x))
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale FL)
          (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) (projectiveBundlePoint x))
        (fun t => (congrArg (fun r : LocallyConstant x.base ℕ => r t)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso
            (E := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
              (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL)
              (projectiveBundlePoint x)) (F := L.pullback x)
            ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)))).trans
          (hL x t))
        (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x) := by
  let EFl := projectiveBundleTestModule hY
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
    (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ
      (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
        ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ)))) (projectiveBundlePoint x)
  let EF := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)
  let EL := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
    (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)
  let θ : (EFl.dual).obj ≅ (EF.dual ⊗ EL.dual).obj :=
    (Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x).op).symm ≪≫
            finiteLocallyFree_dualTensorIso EF EL) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι EF.dual EL.dual).symm
  let D := (EFl.dual).obj
  let D' := EF.dual.obj ⊗ EL.dual.obj
  let eθ : (Scheme.Modules.pullback (𝟙 x.base)).obj D ≅ D' :=
    (Scheme.Modules.pullbackId x.base).app D ≪≫ θ
  let k := @Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base) D D' _ _ eθ.hom
    (IsIso.epi_of_iso _)
  letI : IsIso k :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 x.base) D D' eθ).isIso_fst_of_isIso
      (inst := ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩)
  let θB : D'.projectiveBundle ≅ D.projectiveBundle := asIso k
  let KL : TauCeti.AlgebraicGeometry.InvertibleSheaf x.base :=
    ⟨EL.dual.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
      (fun t => by
        rw [FiniteLocallyFreeSheaf.rank_dual_apply]
        exact (congrArg (fun r : LocallyConstant x.base ℕ => r t)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := EL) (F := L.pullback x)
            ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)))).trans
          (hL x t))⟩
  letI : EF.dual.obj.IsLocallyFree := EF.dual.property.1
  letI : EF.dual.obj.IsQuasicoherent := inferInstanceAs EF.dual.obj.IsQuasicoherent
  apply Iso.ext
  rw [schemeTensorTwistPointIso_hom]
  show (θB.symm ≪≫ schemeProjectiveBundleTwistIso x.base EF.dual.obj KL).hom =
      @CategoryTheory.inv _ _ _ _
        (@Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base) EFl.dual.obj
          (EF.dual.obj ⊗ EL.dual.obj) _ _
          (((Scheme.Modules.pullbackId x.base).app EFl.dual.obj ≪≫ θ).hom)
          (IsIso.epi_of_iso _))
        ((projectiveBundleMap_ofIso_isPullback (𝟙 x.base) EFl.dual.obj
            (EF.dual.obj ⊗ EL.dual.obj)
            ((Scheme.Modules.pullbackId x.base).app EFl.dual.obj ≪≫ θ)).isIso_fst_of_isIso
          ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩) ≫
        (schemeProjectiveBundleTwistIso x.base EF.dual.obj
          ⟨EL.dual.obj,
            (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
              (fun t => by
                rw [FiniteLocallyFreeSheaf.rank_dual_apply]
                exact (congrArg (fun r : LocallyConstant x.base ℕ => r t)
                  (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := EL) (F := L.pullback x)
                    ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
                      (stackProjectiveBundle_testModuleIsoPullbackCompatible
                        Y hY L hL x)))).trans (hL x t))⟩).hom
  rfl

/-- The pullback tensor comparison for finite locally free sheaves, as an isomorphism
from the pullback of a tensor product to the tensor product of pullbacks. -/
noncomputable def stackProjectiveBundlePullbackTensorIso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (A B : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback g).obj (A ⊗ B) ≅
      (FiniteLocallyFreeSheaf.pullback g).obj A ⊗ (FiniteLocallyFreeSheaf.pullback g).obj B :=
  letI : A.obj.IsQuasicoherent :=
    letI : A.obj.IsLocallyFree := A.property.1
    inferInstance
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (A ⊗ B)) ≪≫
      (Scheme.Modules.pullback g).mapIso
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) A.obj B.obj) ≪≫
      MonoidalCategory.tensorIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g A).symm)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g B).symm) ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
        ((FiniteLocallyFreeSheaf.pullback g).obj A) ((FiniteLocallyFreeSheaf.pullback g).obj B))

/-- The inverse of the pullback tensor comparison, written as the composite of module
isomorphisms used by `finiteLocallyFree_dualTensorIso_naturality`. -/
theorem stackProjectiveBundlePullbackTensorIso_symm {T' T : Scheme.{u}} (g : T' ⟶ T)
    (A B : FiniteLocallyFreeSheaf T) :
    (stackProjectiveBundlePullbackTensorIso g A B).symm =
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
        ((Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
            ((FiniteLocallyFreeSheaf.pullback g).obj A)
            ((FiniteLocallyFreeSheaf.pullback g).obj B)).symm ≪≫
          MonoidalCategory.tensorIso
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g A).symm).symm
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g B).symm).symm ≪≫
          Functor.Monoidal.μIso (Scheme.Modules.pullback g) A.obj B.obj ≪≫
          (Scheme.Modules.pullback g).mapIso
            (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B) ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (A ⊗ B)).symm) := by
  apply Iso.ext
  apply Iso.inv_ext
  apply ObjectProperty.hom_ext
  simp [stackProjectiveBundlePullbackTensorIso]

/-- The underlying module morphism of the pullback tensor comparison, written as the
composite of module isomorphisms used by `finiteLocallyFree_dualTensorIso_naturality`. -/
theorem stackProjectiveBundlePullbackTensorIso_hom_hom {T' T : Scheme.{u}} (g : T' ⟶ T)
    (A B : FiniteLocallyFreeSheaf T) :
    (stackProjectiveBundlePullbackTensorIso g A B).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (A ⊗ B)) ≫
        (Scheme.Modules.pullback g).map
          (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) A.obj B.obj ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g A).symm ⊗ₘ
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g B).symm) ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
          ((FiniteLocallyFreeSheaf.pullback g).obj A)
          ((FiniteLocallyFreeSheaf.pullback g).obj B)).hom := by
  simp [stackProjectiveBundlePullbackTensorIso]

/-- Naturality of the pullback tensor comparison on tensor products of isomorphisms. -/
theorem stackProjectiveBundlePullbackTensorIso_mapIso_tensorIso {T' T : Scheme.{u}}
    (g : T' ⟶ T) {A A' B B' : FiniteLocallyFreeSheaf T} (a : A ≅ A') (b : B ≅ B') :
    (FiniteLocallyFreeSheaf.pullback g).mapIso (a ⊗ᵢ b) =
      stackProjectiveBundlePullbackTensorIso g A B ≪≫
        ((FiniteLocallyFreeSheaf.pullback g).mapIso a ⊗ᵢ
          (FiniteLocallyFreeSheaf.pullback g).mapIso b) ≪≫
        (stackProjectiveBundlePullbackTensorIso g A' B').symm := by
  have h := finiteLocallyFree_pullback_tensor_naturality g a b
  have h' : stackProjectiveBundlePullbackTensorIso g A B ≪≫
      ((FiniteLocallyFreeSheaf.pullback g).mapIso a ⊗ᵢ
        (FiniteLocallyFreeSheaf.pullback g).mapIso b) =
      (FiniteLocallyFreeSheaf.pullback g).mapIso (a ⊗ᵢ b) ≪≫
        stackProjectiveBundlePullbackTensorIso g A' B' := by
    simpa only [stackProjectiveBundlePullbackTensorIso] using h
  calc
    (FiniteLocallyFreeSheaf.pullback g).mapIso (a ⊗ᵢ b) =
        ((FiniteLocallyFreeSheaf.pullback g).mapIso (a ⊗ᵢ b) ≪≫
          stackProjectiveBundlePullbackTensorIso g A' B') ≪≫
          (stackProjectiveBundlePullbackTensorIso g A' B').symm := by simp
    _ = (stackProjectiveBundlePullbackTensorIso g A B ≪≫
          ((FiniteLocallyFreeSheaf.pullback g).mapIso a ⊗ᵢ
            (FiniteLocallyFreeSheaf.pullback g).mapIso b)) ≪≫
          (stackProjectiveBundlePullbackTensorIso g A' B').symm := by
      rw [← h']
    _ = stackProjectiveBundlePullbackTensorIso g A B ≪≫
          ((FiniteLocallyFreeSheaf.pullback g).mapIso a ⊗ᵢ
            (FiniteLocallyFreeSheaf.pullback g).mapIso b) ≪≫
          (stackProjectiveBundlePullbackTensorIso g A' B').symm := by simp [Iso.trans_assoc]

/-- Naturality of the test-module tensor comparison: the comparison for `F ⊗ L` along a
test-object arrow is the tensor product of the comparisons for `F` and `L`, transported
along the pullback tensor comparison. -/
theorem stackProjectiveBundleTestModuleTensorIso_trans {K : Type u} [Field K]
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
    let EF := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)
    let EL := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
      (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)
    stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale FL)
        (stackFiniteLocallyFree_toEtale_hasRank hY FL ρ hFL) a ≪≫
        stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x' =
      (FiniteLocallyFreeSheaf.pullback a.base).mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x) ≪≫
        stackProjectiveBundlePullbackTensorIso a.base EF EL ≪≫
        (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a ⊗ᵢ
          stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a) := by
  have hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor F L).pullback x).rank t = ρ :=
    fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x) (L.pullback x) t).trans
      ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))
  have hφFL := stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY
    (stackFiniteLocallyFree_tensor F L) hFL a
  have hφF := stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY F hF a
  have hφL := stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY L hL a
  have key : ∀ {A B C D : FiniteLocallyFreeSheaf x'.base} (u : A ≅ B) (v : B ≅ C) (w : A ≅ D)
      (z : D ≅ C), u ≪≫ v = w ≪≫ z → w.symm ≪≫ u = z ≪≫ v.symm := by
    intro A B C D u v w z h
    apply Iso.ext
    have h1 := congrArg Iso.hom h
    simp only [Iso.trans_hom] at h1
    simp only [Iso.trans_hom, Iso.symm_hom]
    calc w.inv ≫ u.hom = w.inv ≫ (u.hom ≫ v.hom) ≫ v.inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = w.inv ≫ (w.hom ≫ z.hom) ≫ v.inv := by rw [h1]
      _ = z.hom ≫ v.inv := by
          rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have keyF := key _ _ _ _ hφF
  have keyL := key _ _ _ _ hφL
  have hFLpullback (z : Y.X.toSchPseudofunctor.CoGrothendieck) :
      (stackFiniteLocallyFree_tensor F L).pullback z = F.pullback z ⊗ L.pullback z := rfl
  have htransFLBase : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor F L) a =
      stackProjectiveBundlePullbackTensorIso a.base (F.pullback x) (L.pullback x) ≪≫
        (stackFiniteLocallyFree_trans F a ⊗ᵢ stackFiniteLocallyFree_trans L a) := by
    change stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_ofTrans
          (fun z => F.pullback z ⊗ L.pullback z)
          (fun {z' z} b =>
            letI : (F.pullback z).obj.IsQuasicoherent :=
              letI : (F.pullback z).obj.IsLocallyFree := (F.pullback z).property.1
              inferInstance
            stackProjectiveBundlePullbackTensorIso b.base (F.pullback z) (L.pullback z) ≪≫
              MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans F b)
                (stackFiniteLocallyFree_trans L b))
          (stackFiniteLocallyFree_tensor_coherence F L).1
          (stackFiniteLocallyFree_tensor_coherence F L).2) a = _
    exact stackFiniteLocallyFree_trans_ofTrans
      (fun z => F.pullback z ⊗ L.pullback z)
      (fun {z' z} b =>
        letI : (F.pullback z).obj.IsQuasicoherent :=
          letI : (F.pullback z).obj.IsLocallyFree := (F.pullback z).property.1
          inferInstance
        stackProjectiveBundlePullbackTensorIso b.base (F.pullback z) (L.pullback z) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans F b)
            (stackFiniteLocallyFree_trans L b))
      (stackFiniteLocallyFree_tensor_coherence F L).1
      (stackFiniteLocallyFree_tensor_coherence F L).2 a
  have htransFLHom : (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor F L) a).hom =
      (stackProjectiveBundlePullbackTensorIso a.base (F.pullback x) (L.pullback x) ≪≫
        (stackFiniteLocallyFree_trans F a ⊗ᵢ stackFiniteLocallyFree_trans L a)).hom :=
    congrArg Iso.hom htransFLBase
  have hψx : stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x =
      stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
          (stackFiniteLocallyFree_tensor F L) hFL x ≪≫
        ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).symm ⊗ᵢ
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x).symm) := rfl
  have hψx' : stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x' =
      stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
          (stackFiniteLocallyFree_tensor F L) hFL x' ≪≫
        ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm ⊗ᵢ
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm) := rfl
  calc stackProjNativeComparison Y.X hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
        (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) a ≪≫
        stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x'
      = (stackProjNativeComparison Y.X hY
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
          (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) a ≪≫
          stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
            (stackFiniteLocallyFree_tensor F L) hFL x') ≪≫
          ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm ⊗ᵢ
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm) := by
        rw [hψx']
        rfl
    _ = ((FiniteLocallyFreeSheaf.pullback a.base).mapIso
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
              (stackFiniteLocallyFree_tensor F L) hFL x) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor F L) a) ≪≫
          ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm ⊗ᵢ
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm) := by
        rw [hφFL]
    _ = (FiniteLocallyFreeSheaf.pullback a.base).mapIso
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
              (stackFiniteLocallyFree_tensor F L) hFL x) ≪≫
          stackProjectiveBundlePullbackTensorIso a.base (F.pullback x) (L.pullback x) ≪≫
          ((stackFiniteLocallyFree_trans F a ≪≫
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm) ⊗ᵢ
            (stackFiniteLocallyFree_trans L a ≪≫
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm)) := by
        exact (congrArg (fun t => (((FiniteLocallyFreeSheaf.pullback a.base).mapIso (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY (stackFiniteLocallyFree_tensor F L) hFL x)) ≪≫ t) ≪≫ ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm ⊗ᵢ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm)) htransFLBase).trans
          ((Iso.trans_assoc _ _ _).trans ((congrArg (Iso.trans ((FiniteLocallyFreeSheaf.pullback a.base).mapIso (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY (stackFiniteLocallyFree_tensor F L) hFL x))) (Iso.trans_assoc _ _ _)).trans
            (congrArg (fun z => ((FiniteLocallyFreeSheaf.pullback a.base).mapIso (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY (stackFiniteLocallyFree_tensor F L) hFL x)) ≪≫ stackProjectiveBundlePullbackTensorIso a.base (F.pullback x) (L.pullback x) ≪≫ z) (Stacks.CategoryTheory.MonoidalCategory.tensorIso_trans (stackFiniteLocallyFree_trans F a) (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x').symm (stackFiniteLocallyFree_trans L a) (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x').symm).symm)))
    _ = (FiniteLocallyFreeSheaf.pullback a.base).mapIso
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
              (stackFiniteLocallyFree_tensor F L) hFL x) ≪≫
          stackProjectiveBundlePullbackTensorIso a.base (F.pullback x) (L.pullback x) ≪≫
          (((FiniteLocallyFreeSheaf.pullback a.base).mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x)).symm ≪≫
            stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a ⊗ᵢ
            ((FiniteLocallyFreeSheaf.pullback a.base).mapIso
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)).symm ≪≫
            stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale L)
              (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a) := by
        rw [keyF, keyL]
    _ = (FiniteLocallyFreeSheaf.pullback a.base).mapIso
          (stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x) ≪≫
        stackProjectiveBundlePullbackTensorIso a.base
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)) ≪≫
        (stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a ⊗ᵢ
          stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a) := by
        rw [hψx]
        let φF := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x
        let φL := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x
        let φFL := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
          (stackFiniteLocallyFree_tensor F L) hFL x
        have hmap := CategoryTheory.Functor.mapIso_trans
          (FiniteLocallyFreeSheaf.pullback a.base) φFL (φF.symm ⊗ᵢ φL.symm)
        let q := stackProjectiveBundlePullbackTensorIso a.base
          (F.pullback x) (L.pullback x)
        let q' := stackProjectiveBundlePullbackTensorIso a.base
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
            (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x))
        let nF := stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) a
        let nL := stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale L)
          (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) a
        rw [hmap]
        have hqRaw := stackProjectiveBundlePullbackTensorIso_mapIso_tensorIso
          a.base φF.symm φL.symm
        have hq := by simpa only [CategoryTheory.Functor.mapIso_symm] using hqRaw
        have hq' : q ≪≫
            (((FiniteLocallyFreeSheaf.pullback a.base).mapIso φF).symm ⊗ᵢ
              ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φL).symm) =
            (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φF.symm ⊗ᵢ φL.symm) ≪≫ q' := by
          calc
            q ≪≫ (((FiniteLocallyFreeSheaf.pullback a.base).mapIso φF).symm ⊗ᵢ
                ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φL).symm) =
              (q ≪≫ (((FiniteLocallyFreeSheaf.pullback a.base).mapIso φF).symm ⊗ᵢ
                ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φL).symm) ≪≫ q'.symm) ≪≫ q' := by
              simp [Iso.trans_assoc]
            _ = _ := by
              exact congrArg (fun z => z ≪≫ q') hq.symm
        rw [Stacks.CategoryTheory.MonoidalCategory.tensorIso_trans]
        calc
          ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φFL ≪≫ q ≪≫
              (((FiniteLocallyFreeSheaf.pullback a.base).mapIso φF).symm ⊗ᵢ
                ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φL).symm)) ≪≫ (nF ⊗ᵢ nL) =
            ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φFL ≪≫
              (q ≪≫ (((FiniteLocallyFreeSheaf.pullback a.base).mapIso φF).symm ⊗ᵢ
                ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φL).symm))) ≪≫ (nF ⊗ᵢ nL) := by
            simp [Iso.trans_assoc]
          _ = ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φFL ≪≫
              ((FiniteLocallyFreeSheaf.pullback a.base).mapIso (φF.symm ⊗ᵢ φL.symm) ≪≫ q')) ≪≫
                (nF ⊗ᵢ nL) := by
            exact congrArg (fun z =>
              ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φFL ≪≫ z) ≪≫ (nF ⊗ᵢ nL)) hq'
          _ = ((FiniteLocallyFreeSheaf.pullback a.base).mapIso φFL ≪≫
              (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φF.symm ⊗ᵢ φL.symm) ≪≫ q') ≪≫
                (nF ⊗ᵢ nL) := by simp [Iso.trans_assoc]

end HodgeAtoms.Stack
