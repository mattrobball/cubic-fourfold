module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_0
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
import Mathlib.Topology.Sheaves.Abelian

@[expose] public noncomputable section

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































private theorem pullback_section_comp_naturality {T P : Scheme.{u}} (s : T ⟶ P) (π : P ⟶ T)
    (hs : s ≫ π = 𝟙 T) {A B : T.Modules} (φ : A ⟶ B) :
    ((Scheme.Modules.pullbackComp s π).hom.app A ≫ (Scheme.Modules.pullbackCongr hs).hom.app A ≫
        (Scheme.Modules.pullbackId T).hom.app A) ≫ φ =
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback π).map φ) ≫
        ((Scheme.Modules.pullbackComp s π).hom.app B ≫
          (Scheme.Modules.pullbackCongr hs).hom.app B ≫ (Scheme.Modules.pullbackId T).hom.app B) := by
  have := ((Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
    Scheme.Modules.pullbackId T).hom.naturality φ).symm
  simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Functor.comp_map,
    Functor.id_map] using this

private theorem isIso_tautCoord {T P : Scheme.{u}} (s : T ⟶ P) (π : P ⟶ T) (hs : s ≫ π = 𝟙 T)
    {K : T.Modules} {L : P.Modules} {A A' B : T.Modules} (h : K = (Scheme.Modules.pullback s).obj L)
    (j : L ⟶ (Scheme.Modules.pullback π).obj A) (t : A ⟶ A') (sn : A' ⟶ B)
    (H : IsIso ((Scheme.Modules.pullback s).map (j ≫ (Scheme.Modules.pullback π).map (t ≫ sn)))) :
    IsIso ((eqToHom h ≫ (Scheme.Modules.pullback s).map j ≫
      (Scheme.Modules.pullbackComp s π).hom.app A ≫ (Scheme.Modules.pullbackCongr hs).hom.app A ≫
        (Scheme.Modules.pullbackId T).hom.app A ≫ t) ≫ sn) := by
  have hnat := pullback_section_comp_naturality s π hs (t ≫ sn)
  have e : (eqToHom h ≫ (Scheme.Modules.pullback s).map j ≫
      (Scheme.Modules.pullbackComp s π).hom.app A ≫ (Scheme.Modules.pullbackCongr hs).hom.app A ≫
        (Scheme.Modules.pullbackId T).hom.app A ≫ t) ≫ sn =
      eqToHom h ≫ (Scheme.Modules.pullback s).map (j ≫ (Scheme.Modules.pullback π).map (t ≫ sn)) ≫
        ((Scheme.Modules.pullbackComp s π).hom.app B ≫
          (Scheme.Modules.pullbackCongr hs).hom.app B ≫ (Scheme.Modules.pullbackId T).hom.app B) := by
    simp only [Category.assoc] at hnat
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [← hnat]
  rw [e]
  infer_instance

private theorem isIso_of_eq_aux {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y} (h : f = g)
    (H : IsIso g) : IsIso f := h ▸ H

theorem projectiveCompletionGraphSection_mem_affineChart
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    projectiveCompletionInAffineChart X hX E hE
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
      (projectiveCompletionGraphSection X hX E hE bundle v) := by
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let O_T : FiniteLocallyFreeSheaf x.base :=
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let D0 := projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
  let testToF₀ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
    (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x
  let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
  let sTop : Γ((E.pullback x).obj, ⊤) :=
    ((Scheme.Modules.pullbackId v.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
  let eHom : O_T ⟶ E.pullback x :=
    ObjectProperty.homMk
      ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
  let graphIncl : O_T ⟶ E.pullback x ⊞ O_T := biprod.lift eHom (𝟙 O_T)
  let g : O_T ⟶ D0 := graphIncl ≫ testToF₀.inv
  let p : D0 ⟶ O_T := testToF₀.hom ≫
    (biprod.snd : (projectiveCompletionBundle X E).pullback x ⟶
      (stackFiniteLocallyFree_unit X.X).pullback x)
  have hgs : graphIncl ≫ (biprod.snd : E.pullback x ⊞ O_T ⟶ O_T) = 𝟙 O_T :=
    biprod.lift_snd eHom (𝟙 O_T)
  have hgp : g ≫ p = 𝟙 O_T := by
    change (graphIncl ≫ testToF₀.inv) ≫ testToF₀.hom ≫ _ = _
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    exact hgs
  let D := dualQuasicoherent D0
  have hqg : projectiveCompletionGraphQuot X hX E hE bundle v =
      (Scheme.Modules.pullbackId x.base).hom.app D.obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom := by
    change _ = _ ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (testToF₀.inv.op ≫ graphIncl.op)).hom
    erw [Functor.map_comp]
    rfl
  have hcoord := projectiveCompletionGraphSection_schemeCoord D0 p g hgp
    (projectiveCompletionGraphQuot X hX E hE bundle v)
    (projectiveCompletionGraphQuot_epi X hX E hE bundle v) hqg
  let sec := (projectiveCompletionGraphSection X hX E hE bundle v).1
  let π := @Scheme.Modules.projectiveBundleπ x.base D.obj D.property
  change IsIso (tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)
      (projectiveCompletionPointOfSection X hX E hE x
        (projectiveCompletionGraphSection X hX E hE bundle v)) ≫
    (biprod.snd : (projectiveCompletionBundle X E).pullback x ⟶
      (stackFiniteLocallyFree_unit X.X).pullback x).hom)
  unfold tautologicalInclAtPoint
  have hcoordB : IsIso ((Scheme.Modules.pullback sec).map (schemeTautologicalIncl D0 ≫
      (Scheme.Modules.pullback π).map (testToF₀.hom.hom ≫
        (biprod.snd : (projectiveCompletionBundle X E).pullback x ⟶
          (stackFiniteLocallyFree_unit X.X).pullback x).hom))) := hcoord
  apply isIso_tautCoord
  refine isIso_of_eq_aux ?_ hcoordB
  congr 1

















end ProjectiveCompletionData

end HodgeAtoms.Stack
