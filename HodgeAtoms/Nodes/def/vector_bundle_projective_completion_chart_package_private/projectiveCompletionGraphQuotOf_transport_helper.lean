module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans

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

/-- Transport of the dual graph quotient map along a test-point arrow `f : x' ⟶ x`,
whenever the upper map `eHom' : 𝒪_{x'} ⟶ E_{x'}` is the pullback of the lower map
`eHom : 𝒪_x ⟶ E_x` transported by the trivial pullback isomorphism and the transition
isomorphism of `E`. -/
@[blueprint "projectiveCompletionGraphQuotOf_transport_of_eHom_eq"]
theorem projectiveCompletionGraphQuotOf_transport_of_eHom_eq
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (eHom' : (InvertibleSheaf.toFiniteLocallyFree x'.base).obj (InvertibleSheaf.trivial x'.base) ⟶
      E.pullback x')
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base) ⟶
      E.pullback x)
    (heHom : eHom' = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
      (FiniteLocallyFreeSheaf.pullback f.base).map eHom ≫
      (stackFiniteLocallyFree_trans E f).hom) :
    let F := projectiveCompletionBundle X E
    let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
    let Fₑ := stackFiniteLocallyFree_toEtale F
    let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
    let D := (projectiveBundleTestDual hX Fₑ hFₑ x).obj
    let quotOf (y : X.X.toSchPseudofunctor.CoGrothendieck)
        (m : (InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base) ⟶
          E.pullback y) :
        (Scheme.Modules.pullback (𝟙 y.base)).obj
            (dualQuasicoherent (projectiveBundleTestModule hX Fₑ hFₑ
              (projectiveBundlePoint y))).obj ⟶
          ((InvertibleSheaf.toFiniteLocallyFree y.base).obj
            (InvertibleSheaf.trivial y.base)).dual.obj :=
      (Scheme.Modules.pullbackId y.base).hom.app _ ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF y).inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.lift m (𝟙 _)).op).hom
    (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app D ≫
      (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app D ≫
      (Scheme.Modules.pullback (𝟙 x'.base)).map (projectiveBundleTestDualIso hX Fₑ hFₑ f).hom ≫
      quotOf x' eHom' =
    (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app D ≫
      (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app D ≫
      (Scheme.Modules.pullback f.base).map (quotOf x eHom) ≫
      (trivialDualPullbackIso f.base).hom := by
  dsimp only
  let F0 := projectiveCompletionBundle X E
  let hF0 := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fet := stackFiniteLocallyFree_toEtale F0
  let hFet := stackFiniteLocallyFree_toEtale_hasRank hX F0 (r + 1) hF0
  let D0 : ∀ y : X.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base :=
    fun y => projectiveBundleTestModule hX Fet hFet (projectiveBundlePoint y)
  let φ : ∀ y : X.X.toSchPseudofunctor.CoGrothendieck, D0 y ≅ F0.pullback y :=
    fun y => stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F0 hF0 y
  let graphIncl' : (InvertibleSheaf.toFiniteLocallyFree x'.base).obj
        (InvertibleSheaf.trivial x'.base) ⟶
      E.pullback x' ⊞ (InvertibleSheaf.toFiniteLocallyFree x'.base).obj
        (InvertibleSheaf.trivial x'.base) :=
    biprod.lift eHom' (𝟙 _)
  let graphIncl : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶
      E.pullback x ⊞ (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) :=
    biprod.lift eHom (𝟙 _)
  -- Step 1: cancel pullbackCongr/pullbackComp/pullbackId on the left.
  have hL : (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
        (projectiveBundleTestDual hX Fet hFet x).obj ≫
      (Scheme.Modules.pullback (𝟙 x'.base)).map
        (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
      ((Scheme.Modules.pullbackId x'.base).hom.app (dualQuasicoherent (D0 x')).obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom) =
    (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom := by
    have hC2 : (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullbackId x'.base).hom.app
          ((Scheme.Modules.pullback f.base).obj
            (projectiveBundleTestDual hX Fet hFet x).obj) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).hom.app
        (projectiveBundleTestDual hX Fet hFet x).obj := by
      have h := congrArg (fun τ => τ.app (projectiveBundleTestDual hX Fet hFet x).obj)
        (Scheme.Modules.pseudofunctor_right_unitality f.base)
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
      exact h
    have hnat' : (Scheme.Modules.pullbackId x'.base).hom.app
          ((Scheme.Modules.pullback f.base).obj
            (projectiveBundleTestDual hX Fet hFet x).obj) ≫
        (projectiveBundleTestDualIso hX Fet hFet f).hom =
      (Scheme.Modules.pullback (𝟙 x'.base)).map
          (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
        (Scheme.Modules.pullbackId x'.base).hom.app
          (projectiveBundleTestDual hX Fet hFet x').obj :=
      ((Scheme.Modules.pullbackId x'.base).hom.naturality
        (projectiveBundleTestDualIso hX Fet hFet f).hom).symm
    let tail := (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom
    have step1 : (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullback (𝟙 x'.base)).map
          (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
        ((Scheme.Modules.pullbackId x'.base).hom.app
          (projectiveBundleTestDual hX Fet hFet x').obj ≫ tail) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        ((Scheme.Modules.pullback (𝟙 x'.base)).map
            (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
          (Scheme.Modules.pullbackId x'.base).hom.app
            (projectiveBundleTestDual hX Fet hFet x').obj) ≫ tail :=
      congrArg (fun k => (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app _ ≫
        (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app _ ≫ k)
        (Category.assoc _ _ _).symm
    have step2 : (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        (Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        ((Scheme.Modules.pullback (𝟙 x'.base)).map
            (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
          (Scheme.Modules.pullbackId x'.base).hom.app
            (projectiveBundleTestDual hX Fet hFet x').obj) ≫ tail =
      ((Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        ((Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackId x'.base).hom.app
            ((Scheme.Modules.pullback f.base).obj
              (projectiveBundleTestDual hX Fet hFet x).obj))) ≫
        (projectiveBundleTestDualIso hX Fet hFet f).hom ≫ tail := by
      rw [← hnat']
      aesop_cat
    have step3 : ((Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
          (projectiveBundleTestDual hX Fet hFet x).obj ≫
        ((Scheme.Modules.pullbackComp (𝟙 x'.base) f.base).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫
          (Scheme.Modules.pullbackId x'.base).hom.app
            ((Scheme.Modules.pullback f.base).obj
              (projectiveBundleTestDual hX Fet hFet x).obj))) ≫
        (projectiveBundleTestDualIso hX Fet hFet f).hom ≫ tail =
      (projectiveBundleTestDualIso hX Fet hFet f).hom ≫ tail :=
      (congrArg (fun θ => ((Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app
            (projectiveBundleTestDual hX Fet hFet x).obj ≫ θ) ≫
          (projectiveBundleTestDualIso hX Fet hFet f).hom ≫ tail) hC2).trans
        ((congrArg (· ≫ (projectiveBundleTestDualIso hX Fet hFet f).hom ≫ tail)
          (Iso.inv_hom_id_app (Scheme.Modules.pullbackCongr (Category.id_comp f.base))
            (projectiveBundleTestDual hX Fet hFet x).obj)).trans (Category.id_comp _))
    exact step1.trans (step2.trans step3)
  -- Step 2: cancel pullbackCongr/pullbackComp/pullbackId on the right.
  have hR : (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
        (dualQuasicoherent (D0 x)).obj ≫
      (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
        (dualQuasicoherent (D0 x)).obj ≫
      (Scheme.Modules.pullback f.base).map
        ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom) ≫
      (trivialDualPullbackIso f.base).hom =
    (Scheme.Modules.pullback f.base).map
        ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom) ≫
      (trivialDualPullbackIso f.base).hom := by
    have hC4 : (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj) =
      𝟙 ((Scheme.Modules.pullback f.base).obj (dualQuasicoherent (D0 x)).obj) := by
      have h2 : (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
            (dualQuasicoherent (D0 x)).obj ≫
          (Scheme.Modules.pullback f.base).map
            ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj) =
        (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).hom.app
          (dualQuasicoherent (D0 x)).obj :=
        congrArg (fun τ => τ.app (dualQuasicoherent (D0 x)).obj)
          (Scheme.Modules.pseudofunctor_left_unitality f.base)
      exact (congrArg ((Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫ ·) h2).trans
        (Iso.inv_hom_id_app (Scheme.Modules.pullbackCongr (Category.comp_id f.base))
          (dualQuasicoherent (D0 x)).obj)
    let tail := (FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom
    have hmap : (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj ≫ tail) =
        (Scheme.Modules.pullback f.base).map
            ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj) ≫
          (Scheme.Modules.pullback f.base).map tail :=
      (Scheme.Modules.pullback f.base).map_comp _ _
    have step1 : (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj ≫ tail) ≫
        (trivialDualPullbackIso f.base).hom =
      ((Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
          (dualQuasicoherent (D0 x)).obj ≫
        (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent (D0 x)).obj)) ≫
        (Scheme.Modules.pullback f.base).map tail ≫
        (trivialDualPullbackIso f.base).hom :=
      (congrArg (fun θ => (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app
            (dualQuasicoherent (D0 x)).obj ≫
          (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app
            (dualQuasicoherent (D0 x)).obj ≫ θ ≫ (trivialDualPullbackIso f.base).hom) hmap).trans
        (by aesop_cat)
    exact step1.trans
      ((congrArg (· ≫ (Scheme.Modules.pullback f.base).map tail ≫
        (trivialDualPullbackIso f.base).hom) hC4).trans (Category.id_comp _))
  -- Step 3: graph-line transport in FiniteLocallyFreeSheaf.
  have htransUnit : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f =
      finiteLocallyFree_trivialPullbackIso f.base :=
    stackFiniteLocallyFree_trans_ofTrans
      (fun y => (InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base))
      (fun {y' y} g => finiteLocallyFree_trivialPullbackIso g.base)
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun {y'' y' y} g₁ g₂ => finiteLocallyFree_trivialPullbackIso_comp g₁.base g₂.base) f
  have htrans : stackFiniteLocallyFree_trans F0 f =
      finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E f)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f) :=
    stackFiniteLocallyFree_trans_ofTrans
      (fun y => E.pullback y ⊞ (stackFiniteLocallyFree_unit X.X).pullback y)
      (fun {y' y} g => finiteLocallyFree_pullbackBiprodIso g.base (E.pullback y)
          ((stackFiniteLocallyFree_unit X.X).pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E g)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) g))
      (fun y => stackFiniteLocallyFree_biprod_trans_id E (stackFiniteLocallyFree_unit X.X) y)
      (fun {y'' y' y} g₁ g₂ => by
        simpa only [Functor.mapIso_trans, Iso.trans_assoc] using
          stackFiniteLocallyFree_biprod_trans_comp E (stackFiniteLocallyFree_unit X.X) g₁ g₂) f
  have hB2 : graphIncl' ≫ (stackFiniteLocallyFree_trans F0 f).inv =
      (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl := by
    apply (cancel_mono (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
      ((stackFiniteLocallyFree_unit X.X).pullback x)).hom).mp
    have h1 : (stackFiniteLocallyFree_trans F0 f).inv ≫
        (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x)).hom =
      biprod.map (stackFiniteLocallyFree_trans E f).inv
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).inv := by
      have hhom : (stackFiniteLocallyFree_trans F0 f).hom =
          (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E f).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom := by
        rw [htrans]; rfl
      apply (cancel_mono (biprod.map (stackFiniteLocallyFree_trans E f).hom
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom)).mp
      have hassoc : ((stackFiniteLocallyFree_trans F0 f).inv ≫
          (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom) ≫
          biprod.map (stackFiniteLocallyFree_trans E f).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom =
        (stackFiniteLocallyFree_trans F0 f).inv ≫
          ((finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E f).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom) :=
        Category.assoc _ _ _
      rw [hassoc]
      have hstep : (stackFiniteLocallyFree_trans F0 f).inv ≫
          ((finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E f).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom) =
        (stackFiniteLocallyFree_trans F0 f).inv ≫ (stackFiniteLocallyFree_trans F0 f).hom :=
        congrArg ((stackFiniteLocallyFree_trans F0 f).inv ≫ ·) hhom.symm
      rw [hstep, Iso.inv_hom_id]
      have hmapid : biprod.map (stackFiniteLocallyFree_trans E f).inv
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).inv ≫
          biprod.map (stackFiniteLocallyFree_trans E f).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).hom =
        𝟙 _ := by
        apply biprod.hom_ext <;> simp
      exact hmapid.symm
    have hPB : (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x)).hom =
        biprod.lift ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.fst)
          ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.snd) :=
      Functor.mapBiprod_hom (FiniteLocallyFreeSheaf.pullback f.base) (E.pullback x)
        ((stackFiniteLocallyFree_unit X.X).pullback x)
    calc (graphIncl' ≫ (stackFiniteLocallyFree_trans F0 f).inv) ≫
          (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom
        = graphIncl' ≫ ((stackFiniteLocallyFree_trans F0 f).inv ≫
            (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
              ((stackFiniteLocallyFree_unit X.X).pullback x)).hom) :=
          Category.assoc _ _ _
      _ = graphIncl' ≫ biprod.map (stackFiniteLocallyFree_trans E f).inv
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f).inv :=
          congrArg (graphIncl' ≫ ·) h1
      _ = ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl) ≫
            (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
              ((stackFiniteLocallyFree_unit X.X).pullback x)).hom := by
          apply biprod.hom_ext
          · have hsec := congrArg (· ≫ (stackFiniteLocallyFree_trans E f).inv) heHom
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hsec
            calc (graphIncl' ≫ biprod.map (stackFiniteLocallyFree_trans E f).inv
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) f).inv) ≫ biprod.fst
                = graphIncl' ≫ biprod.fst ≫ (stackFiniteLocallyFree_trans E f).inv :=
                  (Category.assoc _ _ _).trans
                    (congrArg (graphIncl' ≫ ·)
                      (biprod.map_fst (stackFiniteLocallyFree_trans E f).inv
                        (stackFiniteLocallyFree_trans
                          (stackFiniteLocallyFree_unit X.X) f).inv))
              _ = eHom' ≫ (stackFiniteLocallyFree_trans E f).inv :=
                  (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (stackFiniteLocallyFree_trans E f).inv)
                      (biprod.lift_fst eHom' (𝟙 _)))
              _ = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map eHom := hsec
              _ = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ biprod.fst) := by
                  rw [show graphIncl ≫ biprod.fst = eHom from biprod.lift_fst eHom (𝟙 _)]
              _ = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map biprod.fst := by
                  rw [Functor.map_comp]
              _ = ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl) ≫
                    (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
                      ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
                    biprod.fst :=
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                        (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl ≫ ·)
                      (((congrArg (· ≫ biprod.fst) hPB).trans
                        (biprod.lift_fst ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.fst)
                          ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.snd))).symm)).trans
                      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
          · have hsnd : graphIncl' ≫ biprod.snd = 𝟙 _ := biprod.lift_snd eHom' (𝟙 _)
            have s1 : (graphIncl' ≫ biprod.map (stackFiniteLocallyFree_trans E f).inv
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) f).inv) ≫ biprod.snd =
                graphIncl' ≫ biprod.snd ≫
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) f).inv :=
              (Category.assoc _ _ _).trans
                (congrArg (graphIncl' ≫ ·)
                  (biprod.map_snd (stackFiniteLocallyFree_trans E f).inv
                    (stackFiniteLocallyFree_trans
                      (stackFiniteLocallyFree_unit X.X) f).inv))
            have s2 : graphIncl' ≫ biprod.snd ≫
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) f).inv =
                (stackFiniteLocallyFree_trans
                  (stackFiniteLocallyFree_unit X.X) f).inv :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) f).inv) hsnd).trans (Category.id_comp _))
            have s3 : (stackFiniteLocallyFree_trans
                  (stackFiniteLocallyFree_unit X.X) f).inv =
                (finiteLocallyFree_trivialPullbackIso f.base).inv :=
              congrArg Iso.inv htransUnit
            have s4 : (finiteLocallyFree_trivialPullbackIso f.base).inv =
                (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ biprod.snd) := by
              rw [show graphIncl ≫ biprod.snd = 𝟙 _ from biprod.lift_snd eHom (𝟙 _),
                CategoryTheory.Functor.map_id]
              exact (Category.comp_id _).symm
            have s5 : (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ biprod.snd) =
                (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map biprod.snd := by
              rw [Functor.map_comp]
            have s6 : (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map biprod.snd =
                ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl) ≫
                  (finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
                    ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
                  biprod.snd :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl ≫ ·)
                  (((congrArg (· ≫ biprod.snd) hPB).trans
                    (biprod.lift_snd ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.fst)
                      ((FiniteLocallyFreeSheaf.pullback f.base).map biprod.snd))).symm)).trans
                  ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
            exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have hInter := stackProjectiveBundle_testModuleIsoPullbackCompatible_trans X hX F0 hF0 f
  have hB : graphIncl' ≫ (φ x').inv ≫
        (stackProjNativeComparison X.X hX Fet hFet f).inv =
      (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv) := by
    have hinv : (φ x').inv ≫ (stackProjNativeComparison X.X hX Fet hFet f).inv =
        (stackFiniteLocallyFree_trans F0 f).inv ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map (φ x).inv := by
      have h := congrArg Iso.inv hInter
      simpa only [Iso.trans_inv, Functor.mapIso_inv] using h
    calc graphIncl' ≫ (φ x').inv ≫ (stackProjNativeComparison X.X hX Fet hFet f).inv
        = graphIncl' ≫ ((stackFiniteLocallyFree_trans F0 f).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (φ x).inv) :=
          congrArg (graphIncl' ≫ ·) hinv
      _ = (graphIncl' ≫ (stackFiniteLocallyFree_trans F0 f).inv) ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (φ x).inv :=
          (Category.assoc _ _ _).symm
      _ = ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map graphIncl) ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (φ x).inv :=
          congrArg (· ≫ (FiniteLocallyFreeSheaf.pullback f.base).map (φ x).inv) hB2
      _ = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv) :=
          (Category.assoc _ _ _).trans
            (congrArg ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫ ·)
              (Functor.map_comp _ _ _).symm)
  -- Step 4: dualize in FiniteLocallyFreeSheaf and pass to T.Modules.
  have hFLS : (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op =
      (FiniteLocallyFreeSheaf.pullback f.base).map
          (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl ≫ (φ x).inv).op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base
          ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
            (InvertibleSheaf.trivial x.base))).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFree_trivialPullbackIso f.base).inv.op := by
    have step1 : (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
              (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso f.base).inv.op) := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso f.base).inv.op) =
        ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFree_trivialPullbackIso f.base).inv.op :=
      (Category.assoc _ _ _).symm
    have step3 : ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFree_trivialPullbackIso f.base).inv.op =
        ((FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl ≫ (φ x).inv).op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base))).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFree_trivialPullbackIso f.base).inv.op := by
      rw [FiniteLocallyFreeSheaf.pullbackDualIso_naturality f.base (graphIncl ≫ (φ x).inv)]; rfl
    exact step1.trans (step2.trans (step3.trans (Category.assoc _ _ _)))
  have hcore : (projectiveBundleTestDualIso hX Fet hFet f).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom =
      (Scheme.Modules.pullback f.base).map
          ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom) ≫
        (trivialDualPullbackIso f.base).hom := by
    apply (cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual))).mp
    have htestDualIso : projectiveBundleTestDualIso hX Fet hFet f =
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual)).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x) ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (stackProjNativeComparison X.X hX Fet hFet f).op).symm) := rfl
    have hstep1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual) ≫
          ((projectiveBundleTestDualIso hX Fet hFet f).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom) =
        ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
              (FiniteLocallyFreeSheaf.pullback f.base).map (graphIncl ≫ (φ x).inv)).op).hom := by
      have hsmall : (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op =
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                (FiniteLocallyFreeSheaf.pullback f.base).map
                  (graphIncl ≫ (φ x).inv)).op := by
        have hBop : (stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫
              (φ x').inv.op ≫ graphIncl'.op =
            ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
              (FiniteLocallyFreeSheaf.pullback f.base).map
                (graphIncl ≫ (φ x).inv)).op := congrArg Opposite.op hB
        calc (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                (stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op
            = (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                ((stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫
                  (φ x').inv.op ≫ graphIncl'.op) :=
              congrArg ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫ ·)
                ((congrArg (FiniteLocallyFreeSheaf.dualFunctor.map
                    (stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫ ·)
                  (CategoryTheory.Functor.map_comp _ _ _).symm).trans
                  (CategoryTheory.Functor.map_comp _ _ _).symm)
          _ = (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                ((finiteLocallyFree_trivialPullbackIso f.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback f.base).map
                    (graphIncl ≫ (φ x).inv)).op :=
              congrArg (fun θ => (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map θ) hBop
      rw [htestDualIso]
      convert congrArg (fun θ => θ.hom) hsmall using 1
      calc eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual) ≫
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual).symm ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x) ≪≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (stackProjNativeComparison X.X hX Fet hFet f).op).symm).hom.hom) ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom)
          = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual).symm ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x) ≪≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (stackProjNativeComparison X.X hX Fet hFet f).op).symm).hom.hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom)) :=
            congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual) ≫ ·)
              (Category.assoc _ _ _)
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x) ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (stackProjNativeComparison X.X hX Fet hFet f).op).symm).hom.hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom := by
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom.hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map
                (stackProjNativeComparison X.X hX Fet hFet f).inv.op).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom := by
            have hX : (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x) ≪≫
                  (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                    (stackProjNativeComparison X.X hX Fet hFet f).op).symm).hom.hom =
                (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom.hom ≫
                  (FiniteLocallyFreeSheaf.dualFunctor.map
                    (stackProjNativeComparison X.X hX Fet hFet f).inv.op).hom := rfl
            rw [hX]
            exact Category.assoc _ _ _
        _ = ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D0 x)).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                (stackProjNativeComparison X.X hX Fet hFet f).inv.op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map (φ x').inv.op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map graphIncl'.op).hom := by
            simp only [ObjectProperty.FullSubcategory.comp_hom]
            rfl
    have hstep3 : ((FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl ≫ (φ x).inv).op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base))).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFree_trivialPullbackIso f.base).inv.op).hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D0 x).dual) ≫
          ((Scheme.Modules.pullback f.base).map
              ((FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
                (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom) ≫
            (trivialDualPullbackIso f.base).hom) := by
      rw [trivialDualPullbackIso_hom_eq f.base]
      simp only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom,
        FiniteLocallyFreeSheaf.pullback_map_hom]
      have hZ : (FiniteLocallyFreeSheaf.dualFunctor.map (graphIncl ≫ (φ x).inv).op).hom =
          (FiniteLocallyFreeSheaf.dualFunctor.map (φ x).inv.op).hom ≫
            (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom :=
        congrArg (fun θ => θ.hom)
          ((congrArg FiniteLocallyFreeSheaf.dualFunctor.map
            (op_comp : (graphIncl ≫ (φ x).inv).op = (φ x).inv.op ≫ graphIncl.op)).trans
            (CategoryTheory.Functor.map_comp _ _ _))
      rw [hZ]
      have hY : ((FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base))) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (finiteLocallyFree_trivialPullbackIso f.base).op).symm).hom.hom =
          ((FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (finiteLocallyFree_trivialPullbackIso f.base).inv.op).hom := rfl
      rw [hY]
      rfl
    exact hstep1.trans ((congrArg (fun θ => θ.hom) hFLS).trans hstep3)
  exact hL.trans (hcore.trans hR.symm)

end ProjectiveCompletionData

end HodgeAtoms.Stack
