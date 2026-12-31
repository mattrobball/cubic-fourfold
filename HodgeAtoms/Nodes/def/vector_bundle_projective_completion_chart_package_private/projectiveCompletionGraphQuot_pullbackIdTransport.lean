module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso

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

/-- Left transport of the graph quotient along a morphism of test points `f : v' ⟶ v`
with image `a`. The left composite is, in order: the inverse pullback congruence
component at the dual test module at `x` for the identity law for `a`; the inverse
pullback composition component, at the same dual test module, for the identity on
the scheme underlying `v'` followed by `a`; the pullback along that identity of the
forward test-dual isomorphism at `a`; and the graph quotient at `v'`. It equals the
forward test-dual isomorphism at `a`, followed by the dual (by the finite locally
free dual functor) of the inverse test-module comparison at `x'`, followed by the
dual of the graph-line inclusion at `v'`. -/
@[blueprint "projectiveCompletionGraphQuot_pullbackIdTransport"]
theorem projectiveCompletionGraphQuot_pullbackIdTransport
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) : (Scheme.Modules.pullbackCongr (Category.id_comp ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base)).inv.app
        (projectiveBundleTestDual hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
      (Scheme.Modules.pullbackComp (𝟙 v'.base) ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).inv.app
        (projectiveBundleTestDual hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
      (Scheme.Modules.pullback (𝟙 v'.base)).map
        (projectiveBundleTestDualIso hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f)).hom ≫
      projectiveCompletionGraphQuot X hX E hE bundle v' =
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
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')) (𝟙 _))).op).hom := by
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
  have hG : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck,
      projectiveCompletionGraphQuot X hX E hE bundle w =
        (Scheme.Modules.pullbackId w.base).hom.app
            (projectiveBundleTestDual hX Fet hFet
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).obj ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map
            (φ ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl w).op).hom :=
    fun w => rfl
  have hC2 : (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullbackId v'.base).hom.app
        ((Scheme.Modules.pullback a.base).obj
          (projectiveBundleTestDual hX Fet hFet x).obj) =
    (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).hom.app
      (projectiveBundleTestDual hX Fet hFet x).obj := by
    have h := congrArg (fun τ => τ.app (projectiveBundleTestDual hX Fet hFet x).obj)
      (Scheme.Modules.pseudofunctor_right_unitality a.base)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Category.comp_id] at h
    exact h
  have hL : (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullback (𝟙 v'.base)).map
        (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
      projectiveCompletionGraphQuot X hX E hE bundle v' =
    (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom := by
    have hnat' : (Scheme.Modules.pullbackId v'.base).hom.app
          ((Scheme.Modules.pullback a.base).obj
            (projectiveBundleTestDual hX Fet hFet x).obj) ≫
        (projectiveBundleTestDualIso hX Fet hFet a).hom =
      (Scheme.Modules.pullback (𝟙 v'.base)).map
          (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
        (Scheme.Modules.pullbackId v'.base).hom.app
          (projectiveBundleTestDual hX Fet hFet x').obj :=
      ((Scheme.Modules.pullbackId v'.base).hom.naturality
        (projectiveBundleTestDualIso hX Fet hFet a).hom).symm
    have step1 : (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullback (𝟙 v'.base)).map
          (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
        projectiveCompletionGraphQuot X hX E hE bundle v'
        = (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullback (𝟙 v'.base)).map
              (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
            (Scheme.Modules.pullbackId v'.base).hom.app
              (projectiveBundleTestDual hX Fet hFet x').obj) ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
 := by
          rw [hG v']
          exact congrArg _ (Category.assoc _ _ _).symm
    have step2 : (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullback (𝟙 v'.base)).map
              (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
            (Scheme.Modules.pullbackId v'.base).hom.app
              (projectiveBundleTestDual hX Fet hFet x').obj) ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
        =
        (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullbackId v'.base).hom.app
              ((Scheme.Modules.pullback a.base).obj
                (projectiveBundleTestDual hX Fet hFet x).obj) ≫
            (projectiveBundleTestDualIso hX Fet hFet a).hom) ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
          :=
          congrArg (fun θ => (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
                (projectiveBundleTestDual hX Fet hFet x).obj ≫
              (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
                (projectiveBundleTestDual hX Fet hFet x).obj ≫ θ ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom) hnat'.symm
    have step3 :
        (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullbackId v'.base).hom.app
              ((Scheme.Modules.pullback a.base).obj
                (projectiveBundleTestDual hX Fet hFet x).obj) ≫
            (projectiveBundleTestDualIso hX Fet hFet a).hom) ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
        =
        ((Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
              (projectiveBundleTestDual hX Fet hFet x).obj ≫
            (Scheme.Modules.pullbackId v'.base).hom.app
              ((Scheme.Modules.pullback a.base).obj
                (projectiveBundleTestDual hX Fet hFet x).obj))) ≫
          (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
          := by
          aesop_cat
    have step4 :
        ((Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          ((Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
              (projectiveBundleTestDual hX Fet hFet x).obj ≫
            (Scheme.Modules.pullbackId v'.base).hom.app
              ((Scheme.Modules.pullback a.base).obj
                (projectiveBundleTestDual hX Fet hFet x).obj))) ≫
          (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
        =
        (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom 
          := by
          exact (congrArg (fun θ => ((Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
                  (projectiveBundleTestDual hX Fet hFet x).obj ≫ θ) ≫
                (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom) hC2).trans
              ((congrArg (fun θ => θ ≫ (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom)
                (Iso.inv_hom_id_app (Scheme.Modules.pullbackCongr (Category.id_comp a.base))
                  (projectiveBundleTestDual hX Fet hFet x).obj)).trans
              (Category.id_comp _))
    exact step1.trans (step2.trans (step3.trans step4))
  exact hL

end ProjectiveCompletionData

end HodgeAtoms.Stack
