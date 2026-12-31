module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_eHom_natural
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_dualCore
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_pullbackIdTransport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_pullbackTransport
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

/-- Naturality of the graph quotient: along the image of `f : v' ⟶ v`, the graph
quotient at `v'` equals the pullback of the graph quotient at `v`, transported along
the test-dual isomorphism and the canonical trivial-dual pullback isomorphism. -/
@[blueprint "projectiveCompletionGraphQuot_natural"]
theorem projectiveCompletionGraphQuot_natural
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (Scheme.Modules.pullbackCongr
        (Category.id_comp ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base)).inv.app
        (projectiveBundleTestDual hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE))
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
      ((Scheme.Modules.pullbackComp (𝟙 v'.base)
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).inv.app
          (projectiveBundleTestDual hX
            (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
            (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
              (stackFiniteLocallyFree_biprod_unit_rank E hE))
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
        (Scheme.Modules.pullback (𝟙 v'.base)).map
          (projectiveBundleTestDualIso hX
            (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
            (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
              (stackFiniteLocallyFree_biprod_unit_rank E hE))
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f)).hom ≫
        projectiveCompletionGraphQuot X hX E hE bundle v') =
    (Scheme.Modules.pullbackCongr
        (Category.comp_id ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base)).inv.app
        (projectiveBundleTestDual hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE))
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
      ((Scheme.Modules.pullbackComp
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base (𝟙 v.base)).inv.app
          (projectiveBundleTestDual hX
            (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
            (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
              (stackFiniteLocallyFree_biprod_unit_rank E hE))
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj ≫
        (Scheme.Modules.pullback
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).map
          (projectiveCompletionGraphQuot X hX E hE bundle v) ≫
        (trivialDualPullbackIso
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).hom) := by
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
  have hL : (Scheme.Modules.pullbackCongr (Category.id_comp a.base)).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullbackComp (𝟙 v'.base) a.base).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullback (𝟙 v'.base)).map
        (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
      projectiveCompletionGraphQuot X hX E hE bundle v' =
    (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom := projectiveCompletionGraphQuot_pullbackIdTransport X hX E hE bundle f
  have hR : (Scheme.Modules.pullbackCongr (Category.comp_id a.base)).inv.app
        (dualQuasicoherent (D0 x)).obj ≫
      (Scheme.Modules.pullbackComp a.base (𝟙 v.base)).inv.app
        (dualQuasicoherent (D0 x)).obj ≫
      (Scheme.Modules.pullback a.base).map
        (projectiveCompletionGraphQuot X hX E hE bundle v) ≫
      (trivialDualPullbackIso a.base).hom =
    (Scheme.Modules.pullback a.base).map
        ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v).op).hom) ≫
      (trivialDualPullbackIso a.base).hom := projectiveCompletionGraphQuot_pullbackTransport X hX E hE bundle f
  have hcore : (projectiveBundleTestDualIso hX Fet hFet a).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v').op).hom =
      (Scheme.Modules.pullback a.base).map
          ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl v).op).hom) ≫
        (trivialDualPullbackIso a.base).hom :=
      projectiveCompletionGraphQuot_dualCore X hX E hE bundle f
  exact hL.trans (hcore.trans hR.symm)

end ProjectiveCompletionData

end HodgeAtoms.Stack
