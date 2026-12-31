module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuot_eHom_natural
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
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

/-- Transport of the graph-line inclusion along a morphism of test points, after
composing with the inverse test-module comparison isomorphisms. -/
@[blueprint "projectiveCompletionGraphQuot_graphIncl_trans"]
theorem projectiveCompletionGraphQuot_graphIncl_trans
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (biprod.lift     (ObjectProperty.homMk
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
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')) (𝟙 _)) ≫ ((stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))).inv ≫ ((stackProjNativeComparison X.X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE)) ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f))).inv =
      (finiteLocallyFree_trivialPullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).inv ≫
        (FiniteLocallyFreeSheaf.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).map
          ((biprod.lift           ((ObjectProperty.homMk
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
              E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)) (𝟙 _)) ≫ ((stackProjectiveBundle_testModuleIsoPullbackCompatible X hX (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))).inv) := by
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
  have htransUnit : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a =
      finiteLocallyFree_trivialPullbackIso a.base :=
    stackFiniteLocallyFree_trans_ofTrans
      (fun y => (InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base))
      (fun {y' y} g => finiteLocallyFree_trivialPullbackIso g.base)
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun {y'' y' y} g₁ g₂ => finiteLocallyFree_trivialPullbackIso_comp g₁.base g₂.base) a
  have htrans : stackFiniteLocallyFree_trans F0 a =
      finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E a)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a) :=
    stackFiniteLocallyFree_trans_ofTrans
      (fun y => E.pullback y ⊞ (stackFiniteLocallyFree_unit X.X).pullback y)
      (fun {y' y} g => finiteLocallyFree_pullbackBiprodIso g.base (E.pullback y)
          ((stackFiniteLocallyFree_unit X.X).pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E g)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) g))
      (fun y => stackFiniteLocallyFree_biprod_trans_id E (stackFiniteLocallyFree_unit X.X) y)
      (fun {y'' y' y} g₁ g₂ => by
        simpa only [Functor.mapIso_trans, Iso.trans_assoc] using
          stackFiniteLocallyFree_biprod_trans_comp E (stackFiniteLocallyFree_unit X.X) g₁ g₂) a
  have htransUnit : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a =
      finiteLocallyFree_trivialPullbackIso a.base :=
    stackFiniteLocallyFree_trans_ofTrans
      (fun y => (InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base))
      (fun {y' y} g => finiteLocallyFree_trivialPullbackIso g.base)
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun {y'' y' y} g₁ g₂ => finiteLocallyFree_trivialPullbackIso_comp g₁.base g₂.base) a
  have hsecNat : eHom v' =
      (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (eHom v) ≫
        (stackFiniteLocallyFree_trans E a).hom :=
    projectiveCompletionGraphQuot_eHom_natural X hX E bundle f
  have hgraph : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck,
      graphIncl w = biprod.lift (eHom w) (𝟙 _) := fun w => rfl
  have hB2 : graphIncl v' ≫ (stackFiniteLocallyFree_trans F0 a).inv =
      (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) := by
    apply (cancel_mono (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
      ((stackFiniteLocallyFree_unit X.X).pullback x)).hom).mp
    have h1 : (stackFiniteLocallyFree_trans F0 a).inv ≫
        (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x)).hom =
      biprod.map (stackFiniteLocallyFree_trans E a).inv
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).inv := by
      have hhom : (stackFiniteLocallyFree_trans F0 a).hom =
          (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E a).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom := by
        rw [htrans]
        rfl
      apply (cancel_mono (biprod.map (stackFiniteLocallyFree_trans E a).hom
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom)).mp
      have hassoc : ((stackFiniteLocallyFree_trans F0 a).inv ≫
          (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom) ≫
          biprod.map (stackFiniteLocallyFree_trans E a).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom =
        (stackFiniteLocallyFree_trans F0 a).inv ≫
          ((finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E a).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom) :=
        Category.assoc _ _ _
      rw [hassoc]
      have hstep : (stackFiniteLocallyFree_trans F0 a).inv ≫
          ((finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          biprod.map (stackFiniteLocallyFree_trans E a).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom) =
        (stackFiniteLocallyFree_trans F0 a).inv ≫ (stackFiniteLocallyFree_trans F0 a).hom :=
        congrArg ((stackFiniteLocallyFree_trans F0 a).inv ≫ ·) hhom.symm
      rw [hstep, Iso.inv_hom_id]
      have hmapid : biprod.map (stackFiniteLocallyFree_trans E a).inv
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).inv ≫
          biprod.map (stackFiniteLocallyFree_trans E a).hom
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).hom =
        𝟙 _ := by
        apply biprod.hom_ext <;> simp
      exact hmapid.symm
    have hPB : (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x)).hom =
        biprod.lift ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.fst)
          ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.snd) :=
      Functor.mapBiprod_hom (FiniteLocallyFreeSheaf.pullback a.base) (E.pullback x)
        ((stackFiniteLocallyFree_unit X.X).pullback x)
    calc (graphIncl v' ≫ (stackFiniteLocallyFree_trans F0 a).inv) ≫
          (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x)).hom
        = graphIncl v' ≫ ((stackFiniteLocallyFree_trans F0 a).inv ≫
            (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
              ((stackFiniteLocallyFree_unit X.X).pullback x)).hom) :=
          Category.assoc _ _ _
      _ = graphIncl v' ≫ biprod.map (stackFiniteLocallyFree_trans E a).inv
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) a).inv :=
          congrArg (graphIncl v' ≫ ·) h1
      _ = ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v)) ≫
            (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
              ((stackFiniteLocallyFree_unit X.X).pullback x)).hom := by
          apply biprod.hom_ext
          · have hsec := congrArg (· ≫ (stackFiniteLocallyFree_trans E a).inv) hsecNat
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hsec
            calc (graphIncl v' ≫ biprod.map (stackFiniteLocallyFree_trans E a).inv
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) a).inv) ≫ biprod.fst
                = graphIncl v' ≫ biprod.fst ≫ (stackFiniteLocallyFree_trans E a).inv :=
                  (Category.assoc _ _ _).trans
                    (congrArg (graphIncl v' ≫ ·)
                      (biprod.map_fst (stackFiniteLocallyFree_trans E a).inv
                        (stackFiniteLocallyFree_trans
                          (stackFiniteLocallyFree_unit X.X) a).inv))
              _ = eHom v' ≫ (stackFiniteLocallyFree_trans E a).inv :=
                  (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (stackFiniteLocallyFree_trans E a).inv)
                      (by rw [hgraph]
                          exact biprod.lift_fst (eHom v') (𝟙 _)))
              _ = (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map (eHom v) := hsec
              _ = (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map
                      (graphIncl v ≫ biprod.fst) := by
                  rw [hgraph, biprod.lift_fst]
              _ = (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map biprod.fst := by
                  rw [Functor.map_comp]
              _ = ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v)) ≫
                    (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
                      ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
                    biprod.fst :=
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                        (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) ≫ ·)
                      (((congrArg (· ≫ biprod.fst)
                          hPB).trans
                        (biprod.lift_fst ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.fst) ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.snd))).symm)).trans
                      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
          · have hsnd : graphIncl v' ≫ biprod.snd = 𝟙 _ := by
              rw [hgraph]
              exact biprod.lift_snd (eHom v') (𝟙 _)
            have s1 : (graphIncl v' ≫ biprod.map (stackFiniteLocallyFree_trans E a).inv
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) a).inv) ≫ biprod.snd =
                graphIncl v' ≫ biprod.snd ≫
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) a).inv :=
              (Category.assoc _ _ _).trans
                (congrArg (graphIncl v' ≫ ·)
                  (biprod.map_snd (stackFiniteLocallyFree_trans E a).inv
                    (stackFiniteLocallyFree_trans
                      (stackFiniteLocallyFree_unit X.X) a).inv))
            have s2 : graphIncl v' ≫ biprod.snd ≫
                  (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) a).inv =
                (stackFiniteLocallyFree_trans
                  (stackFiniteLocallyFree_unit X.X) a).inv := by
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (stackFiniteLocallyFree_trans
                    (stackFiniteLocallyFree_unit X.X) a).inv) hsnd).trans
                  (Category.id_comp _))
            have s3 : (stackFiniteLocallyFree_trans
                  (stackFiniteLocallyFree_unit X.X) a).inv =
                (finiteLocallyFree_trivialPullbackIso a.base).inv :=
              congrArg Iso.inv htransUnit
            have s4 : (finiteLocallyFree_trivialPullbackIso a.base).inv =
                (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map
                    (graphIncl v ≫ biprod.snd) := by
              rw [hgraph, biprod.lift_snd, CategoryTheory.Functor.map_id]
              exact (Category.comp_id _).symm
            have s5 : (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map
                    (graphIncl v ≫ biprod.snd) =
                (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map biprod.snd := by
              rw [Functor.map_comp]
            have s6 : (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map biprod.snd =
                ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                  (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v)) ≫
                  (finiteLocallyFree_pullbackBiprodIso a.base (E.pullback x)
                    ((stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
                  biprod.snd :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
                    (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v) ≫ ·)
                  (((congrArg (· ≫ biprod.snd)
                      hPB).trans
                    (biprod.lift_snd ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.fst) ((FiniteLocallyFreeSheaf.pullback a.base).map biprod.snd))).symm)).trans
                  ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
            exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have hInter := stackProjectiveBundle_testModuleIsoPullbackCompatible_trans X hX F0 hF0 a
  have hB : graphIncl v' ≫ (φ x').inv ≫
        (stackProjNativeComparison X.X hX Fet hFet a).inv =
      (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v ≫ (φ x).inv) := by
    have hinv : (φ x').inv ≫ (stackProjNativeComparison X.X hX Fet hFet a).inv =
        (stackFiniteLocallyFree_trans F0 a).inv ≫
          (FiniteLocallyFreeSheaf.pullback a.base).map (φ x).inv := by
      have h := congrArg Iso.inv hInter
      simpa only [Iso.trans_inv, Functor.mapIso_inv] using h
    calc graphIncl v' ≫ (φ x').inv ≫ (stackProjNativeComparison X.X hX Fet hFet a).inv
        = graphIncl v' ≫ ((stackFiniteLocallyFree_trans F0 a).inv ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (φ x).inv) :=
          congrArg (graphIncl v' ≫ ·) hinv
      _ = (graphIncl v' ≫ (stackFiniteLocallyFree_trans F0 a).inv) ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (φ x).inv :=
          (Category.assoc _ _ _).symm
      _ = ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v)) ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (φ x).inv :=
          congrArg (· ≫ (FiniteLocallyFreeSheaf.pullback a.base).map (φ x).inv) hB2
      _ = (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
            (FiniteLocallyFreeSheaf.pullback a.base).map (graphIncl v ≫ (φ x).inv) :=
          (Category.assoc _ _ _).trans
            (congrArg ((finiteLocallyFree_trivialPullbackIso a.base).inv ≫ ·)
              (Functor.map_comp _ _ _).symm)
  exact hB

end ProjectiveCompletionData

end HodgeAtoms.Stack
