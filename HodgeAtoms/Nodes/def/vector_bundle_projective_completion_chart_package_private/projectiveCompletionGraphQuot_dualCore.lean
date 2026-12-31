module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_graphIncl_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

/-- Naturality of the graph quotient at the level of dual test modules, in
finite locally free sheaves. -/
@[blueprint "projectiveCompletionGraphQuot_dualCore"]
theorem projectiveCompletionGraphQuot_dualCore
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (projectiveBundleTestDualIso hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map ((stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))).inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map ((biprod.lift     (ObjectProperty.homMk
        ((InvertibleSheaf.trivialObjIsoUnit
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom ≫
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
            (((Scheme.Modules.pullbackId v'.base).hom.app
                (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).val.app
              (op ⊤)
              ((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).hom.app
                (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))))
                (bundle.universal.1 (op v'))))) :
      (InvertibleSheaf.toFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).obj
          (InvertibleSheaf.trivial
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base) ⟶
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')) (𝟙 _))).op).hom =
      (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).map
          ((FiniteLocallyFreeSheaf.dualFunctor.map ((stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))).inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map ((biprod.lift           ((ObjectProperty.homMk
            ((InvertibleSheaf.trivialObjIsoUnit
                ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).hom ≫
              (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
                (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj).symm
                (((Scheme.Modules.pullbackId v.base).hom.app
                    (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj).val.app
                  (op ⊤)
                  ((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).hom.app
                    (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))))
                    (bundle.universal.1 (op v)))))) :
            (InvertibleSheaf.toFiniteLocallyFree
                ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base) ⟶
              E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)) (𝟙 _))).op).hom) ≫
        (trivialDualPullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).hom := by
  let F0 := projectiveCompletionBundle X E
  let hF0 := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fet := stackFiniteLocallyFree_toEtale F0
  let hFet := stackFiniteLocallyFree_toEtale_hasRank hX F0 (r + 1) hF0
  let a := (Pseudofunctor.CoGrothendieck.map bundle.proj).map f
  let x' := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let D0 : ∀ y : X.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base :=
    fun y => projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint y)
  let φ : ∀ y : X.X.toSchPseudofunctor.CoGrothendieck, D0 y ≅ F0.pullback y :=
    fun y => stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F0 hF0 y
  let sBig : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck, _ :=
    fun w => (E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).hom.app
      (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w))))
      (bundle.universal.1 (op w))
  let sTop : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck,
      Γ((E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).obj, ⊤) :=
    fun w => ((Scheme.Modules.pullbackId w.base).hom.app
      (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).obj).val.app
        (op ⊤) (sBig w)
  let eHom : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck,
      (InvertibleSheaf.toFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w).base).obj
          (InvertibleSheaf.trivial _) ⟶
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w) :=
    fun w => ObjectProperty.homMk
      ((InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w).base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).obj).symm
          (sTop w))
  let graphIncl : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck,
      (InvertibleSheaf.toFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w).base).obj
          (InvertibleSheaf.trivial _) ⟶
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w) ⊞
          (InvertibleSheaf.toFiniteLocallyFree
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w).base).obj
            (InvertibleSheaf.trivial _) :=
    fun w => biprod.lift (eHom w) (𝟙 _)
  have htestDualIso : projectiveBundleTestDualIso hX Fet hFet a =
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
              ((ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
                    (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))) ≪≫
                  projectiveBundleNativeComparison hX Fet hFet a)).op)).symm)) := rfl
  have hd : (ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))) ≪≫
          projectiveBundleNativeComparison hX Fet hFet a)) =
      stackProjNativeComparison X.X hX Fet hFet a := rfl
  have hB : graphIncl v' ≫ (φ x').inv ≫
        (stackProjNativeComparison X.X hX Fet hFet a).inv =
      (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v ≫ (φ x).inv) := projectiveCompletionGraphQuot_graphIncl_trans X hX E hE bundle f
  have hFLS : (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v ≫ (φ x).inv)).op =
      (FiniteLocallyFreeSheaf.pullback a.base).map
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso a.base
          ((InvertibleSheaf.toFiniteLocallyFree
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
            (InvertibleSheaf.trivial
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFree_trivialPullbackIso a.base).inv.op := by
    have step1 : (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
              (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v ≫ (φ x).inv)).op
        = (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map
                ((FiniteLocallyFreeSheaf.pullback a.base).map
                  (graphIncl v ≫ (φ x).inv)).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                (finiteLocallyFree_trivialPullbackIso a.base).inv.op) :=
          by
            rw [op_comp, CategoryTheory.Functor.map_comp]
            rfl
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map
                ((FiniteLocallyFreeSheaf.pullback a.base).map
                  (graphIncl v ≫ (φ x).inv)).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                (finiteLocallyFree_trivialPullbackIso a.base).inv.op)
        =
((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullback a.base).map
                (graphIncl v ≫ (φ x).inv)).op) ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op :=
          (Category.assoc _ _ _).symm
    have step3 : ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullback a.base).map
                (graphIncl v ≫ (φ x).inv)).op) ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op
        =
((FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((InvertibleSheaf.toFiniteLocallyFree
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom) ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op := by
          rw [FiniteLocallyFreeSheaf.pullbackDualIso_naturality a.base
            (graphIncl v ≫ (φ x).inv)]
          rfl
    have step4 : ((FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((InvertibleSheaf.toFiniteLocallyFree
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom) ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op
        =
(FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((InvertibleSheaf.toFiniteLocallyFree
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op :=
          Category.assoc _ _ _
    exact step1.trans (step2.trans (step3.trans step4))
  have htriv' : (trivialDualPullbackIso a.base).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          ((InvertibleSheaf.toFiniteLocallyFree
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
            (InvertibleSheaf.trivial
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base)).dual).symm ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso a.base
            ((InvertibleSheaf.toFiniteLocallyFree
                ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
              (InvertibleSheaf.trivial
                ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base)) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (finiteLocallyFree_trivialPullbackIso a.base).op).symm).hom).hom :=
    trivialDualPullbackIso_hom_eq a.base
  have hcore : (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom =
      (Scheme.Modules.pullback a.base).map
          ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v).op).hom) ≫
        (trivialDualPullbackIso a.base).hom := by
    apply (cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
      (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual))).mp
    have step1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual) ≫
          ((projectiveBundleTestDualIso hX Fet hFet a).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom)
        = ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                (FiniteLocallyFreeSheaf.pullback a.base).map
                  (graphIncl v ≫ (φ x).inv)).op).hom := by
          rw [htestDualIso, hd]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_hom, Iso.symm_hom,
            eqToIso.inv, eqToIso.hom, Functor.mapIso_hom, Functor.mapIso_inv,
            ObjectProperty.ι_map, Iso.op_inv, ObjectProperty.FullSubcategory.comp_hom,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
          have hsmall : (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map
                  (stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫
                FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
                FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op =
              (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map
                  ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map
                      (graphIncl v ≫ (φ x).inv)).op := by
            have hBop : (stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫
                  (φ x').inv.op ≫ (graphIncl v').op =
                ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map
                    (graphIncl v ≫ (φ x).inv)).op := by
              have h := congrArg Opposite.op hB
              exact h
            calc (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map
                    (stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op
                = (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map
                    ((stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫
                      (φ x').inv.op ≫ (graphIncl v').op) :=
                  congrArg (fun θ => (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫ θ)
                    ((congrArg (FiniteLocallyFreeSheaf.dualFunctor.map
                        (stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫ ·)
                      (CategoryTheory.Functor.map_comp _ _ _).symm).trans
                      (CategoryTheory.Functor.map_comp _ _ _).symm)
              _ = (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map
                    ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                      (FiniteLocallyFreeSheaf.pullback a.base).map
                        (graphIncl v ≫ (φ x).inv)).op :=
                  congrArg (fun θ => (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                    FiniteLocallyFreeSheaf.dualFunctor.map θ) hBop
          convert congrArg (fun θ => θ.hom) hsmall using 1
          calc eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual) ≫ ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual).symm ≫ (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom) ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom)
              = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual) ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual).symm ≫ ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom)) :=
                congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual) ≫ ·) (Category.assoc _ _ _)
            _ = eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual).trans (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual).symm) ≫ ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom) :=
                eqToHom_trans_assoc _ _ _
            _ = (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom :=
                (congrArg (· ≫ ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom)) (eqToHom_refl _ _)).trans
                  (Category.id_comp _)
            _ = (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom.hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map
                    (stackProjNativeComparison X.X hX Fet hFet a).inv.op).hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom := by
                have hX : (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackProjNativeComparison X.X hX Fet hFet a).op).symm).hom.hom =
                    (FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom.hom ≫
                      (FiniteLocallyFreeSheaf.dualFunctor.map
                        (stackProjNativeComparison X.X hX Fet hFet a).inv.op).hom := rfl
                rw [hX]
                exact Category.assoc _ _ _
            _ = ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map
                    (stackProjNativeComparison X.X hX Fet hFet a).inv.op ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
                  FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom := by
                simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
                rfl
    have step2 : ((FiniteLocallyFreeSheaf.pullbackDualIso a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                (FiniteLocallyFreeSheaf.pullback a.base).map
                  (graphIncl v ≫ (φ x).inv)).op).hom
        =
((FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((InvertibleSheaf.toFiniteLocallyFree
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op).hom :=
          congrArg (fun θ => θ.hom) hFLS
    have step3 : ((FiniteLocallyFreeSheaf.pullback a.base).map
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso a.base
              ((InvertibleSheaf.toFiniteLocallyFree
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
                (InvertibleSheaf.trivial
                  ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso a.base).inv.op).hom
        =
eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint x)).dual) ≫
            ((Scheme.Modules.pullback a.base).map
                ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v).op).hom) ≫
              (trivialDualPullbackIso a.base).hom) := by
          rw [htriv']
          simp only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom,
            FiniteLocallyFreeSheaf.pullback_map_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.inv,
            Functor.mapIso_hom, Functor.mapIso_inv, ObjectProperty.ι_map, Iso.op_inv]
          have hZ : (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v ≫ (φ x).inv).op).hom =
              (FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v).op).hom :=
            congrArg (fun θ => θ.hom)
              ((congrArg FiniteLocallyFreeSheaf.dualFunctor.map
                (op_comp : (graphIncl v ≫ (φ x).inv).op =
                  (φ x).inv.op ≫ (graphIncl v).op)).trans
                (CategoryTheory.Functor.map_comp _ _ _))
          rw [hZ]
          have hY : ((FiniteLocallyFreeSheaf.pullbackDualIso a.base ((InvertibleSheaf.toFiniteLocallyFree ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj (InvertibleSheaf.trivial ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))) ≪≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (finiteLocallyFree_trivialPullbackIso a.base).op).symm).hom.hom =
              ((FiniteLocallyFreeSheaf.pullbackDualIso a.base ((InvertibleSheaf.toFiniteLocallyFree ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj (InvertibleSheaf.trivial ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base))).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map
                  (finiteLocallyFree_trivialPullbackIso a.base).inv.op).hom := rfl
          rw [hY]
          rfl
    exact step1.trans (step2.trans step3)
  exact hcore

end ProjectiveCompletionData

end HodgeAtoms.Stack
