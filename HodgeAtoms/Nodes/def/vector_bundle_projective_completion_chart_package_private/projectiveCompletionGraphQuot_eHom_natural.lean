module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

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

/-- Transport of the graph-line inclusion along a morphism of test points of the
vector bundle: the inclusion at `v'` is the pullback of the inclusion at `v` along
the image of `f`, transported along the trivial pullback isomorphism and the
transition isomorphism of `E`. -/
@[blueprint "projectiveCompletionGraphQuot_eHom_natural"]
theorem projectiveCompletionGraphQuot_eHom_natural
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck} (f : v' ⟶ v) :
    (ObjectProperty.homMk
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
        E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')) =
      (finiteLocallyFree_trivialPullbackIso
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).inv ≫
        (FiniteLocallyFreeSheaf.pullback
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f).base).map
          ((ObjectProperty.homMk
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
              E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)) ≫
        (stackFiniteLocallyFree_trans E
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).map f)).hom := by
  let a := (Pseudofunctor.CoGrothendieck.map bundle.proj).map f
  let x' := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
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
  have huniv : E.carrier.val.map (op a) (bundle.universal.1 (op v)) =
      bundle.universal.1 (op v') := by
    have h := Functor.sections_property bundle.universal (op f)
    exact h
  have hnatApp : (E.pullbackIso x).inv.app (op (Over.mk a))
        (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)) =
      bundle.universal.1 (op v') := by
    have hhomt : ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
          (bundle.universal.1 (op v)) =
        (((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj).val.app
          (op ⊤)).hom (sTop v) := by
      have h1 : (((Scheme.Modules.pullbackId x.base).inv.app
            (E.pullback x).obj).val.app (op ⊤)).hom (sTop v) = sBig v := by
        exact congrArg (fun η => ((η.app (E.pullback x).obj).val.app (op ⊤)) (sBig v))
          (Scheme.Modules.pullbackId x.base).hom_inv_id
      rw [h1]
    have hnatEl : ((E.pullbackIso x).hom.app (op (Over.mk a))).hom
          ((E.carrier.val.map (op a)).hom (bundle.universal.1 (op v))) =
        a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v) := by
      set g : Over.mk a ⟶ Over.mk (𝟙 x) := Over.homMk a (Category.comp_id a) with hg
      have hnat := (E.pullbackIso x).hom.naturality g.op
      have h2 : ((E.pullbackIso x).hom.app (op (Over.mk a))).hom
            ((E.carrier.val.map (op a)).hom (bundle.universal.1 (op v))) =
          ((E.pullback x).obj.bigPresheaf.map
            ((Over.post (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) (X := x)).map g).op).hom
            (((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
              (bundle.universal.1 (op v))) :=
        congrArg (fun φ => ModuleCat.Hom.hom φ (bundle.universal.1 (op v))) hnat
      refine Eq.trans h2 ?_
      refine Eq.trans (congrArg (fun t => ((E.pullback x).obj.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) (X := x)).map g).op).hom t) hhomt) ?_
      refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigPresheaf_map_apply
        (E.pullback x).obj ((Over.post (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) (X := x)).map g) _) ?_
      refine Eq.trans (AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict_apply
        (E.pullback x).obj ((Over.post (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) (X := x)).map g) _) ?_
      have hsec : a.base.pullbackSections ((Scheme.Modules.pullback (𝟙 x.base)).obj
            (E.pullback x).obj) ⊤
          ((((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj).val.app
            (op ⊤)).hom (sTop v)) =
          (((Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj)).app
            (a.base ⁻¹ᵁ ⊤))
            (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)) :=
        (AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality a.base (E.pullback x).obj ⊤
          ((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj) (sTop v)).symm
      refine Eq.trans (congrArg (fun t => (((Scheme.Modules.pullbackComp a.base
            (𝟙 x.base)).hom.app (E.pullback x).obj ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id a.base)).hom.app
            (E.pullback x).obj).app ⊤ t)) hsec) ?_
      refine Eq.trans (congrArg (fun φ => φ.app ⊤
        ((((Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj)).app
            (a.base ⁻¹ᵁ ⊤))
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))))
        (AlgebraicGeometry.Scheme.Modules.pullbackComp_id_hom a.base (E.pullback x).obj)) ?_
      have hcancelId := congrArg (fun φ => φ.app (E.pullback x).obj)
        (Scheme.Modules.pullbackId x.base).inv_hom_id
      simp only [NatTrans.comp_app] at hcancelId
      show (((Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj) ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj)).app ⊤
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) =
        a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)
      rw [← (Scheme.Modules.pullback a.base).map_comp, hcancelId]
      simp
    have hcancel : ((E.pullbackIso x).inv.app (op (Over.mk a))).hom
          (((E.pullbackIso x).hom.app (op (Over.mk a))).hom
            ((E.carrier.val.map (op a)).hom (bundle.universal.1 (op v)))) =
        (E.carrier.val.map (op a)).hom (bundle.universal.1 (op v)) := by
      have h := congrArg (fun φ => φ.app (op (Over.mk a))) (E.pullbackIso x).hom_inv_id
      exact congrArg (fun φ => φ.hom
        ((E.carrier.val.map (op a)).hom (bundle.universal.1 (op v)))) h
    exact (congrArg (fun t => ((E.pullbackIso x).inv.app (op (Over.mk a))).hom t)
      hnatEl.symm).trans (hcancel.trans huniv)
  have htransApp : ((stackFiniteLocallyFree_trans E a).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (E.pullback x)).symm).val.app
          (op ⊤)).hom (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) =
      sTop v' := by
    have hcancelF : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          a.base (E.pullback x))).val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (E.pullback x)).symm).val.app (op ⊤)).hom
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) =
        a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v) := by
      have h := congrArg (fun φ => φ.val.app (op ⊤))
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (E.pullback x))).inv_hom_id
      exact congrArg (fun φ => φ.hom
        (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) h
    have h := stackFiniteLocallyFree_transApp_top_slice E a
    refine Eq.trans (congrArg (fun φ => φ.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (E.pullback x)).symm).val.app (op ⊤)).hom
        (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)))) h) ?_
    refine Eq.trans (congrArg (fun t => (((Scheme.Modules.pullbackId x'.base).hom.app
        (E.pullback x').obj).val.app (op ⊤)).hom
      (((E.pullbackIso x').hom.app (op (Over.mk (𝟙 x')))).hom
        (((E.pullbackIso x).inv.app (op (Over.mk a))).hom t))) hcancelF) ?_
    exact congrArg (fun u => (((Scheme.Modules.pullbackId x'.base).hom.app
        (E.pullback x').obj).val.app (op ⊤)).hom
      (((E.pullbackIso x').hom.app (op (Over.mk (𝟙 x')))).hom u)) hnatApp
  have hpullApp : (((Scheme.Modules.pullback a.base).map
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (E.pullback x).obj).symm (sTop v))).val.app (op ⊤))
        (a.base.pullbackSections (SheafOfModules.unit x.base.ringCatSheaf) ⊤
          (1 : Γ(x.base, ⊤))) =
      a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v) := by
    have hψ : Scheme.Modules.Hom.app
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (E.pullback x).obj).symm (sTop v)) ⊤ (1 : Γ(x.base, ⊤)) = sTop v := by
      have h := Equiv.apply_symm_apply
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj) (sTop v)
      rw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply] at h
      exact h
    have hnat := AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality a.base
      (SheafOfModules.unit x.base.ringCatSheaf) ⊤
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback x).obj).symm (sTop v)) (1 : Γ(x.base, ⊤))
    rw [hψ, AlgebraicGeometry.Scheme.Modules.Hom.app_apply] at hnat
    simp only [TopologicalSpace.Opens.map_top] at hnat
    exact hnat
  have hmorph : (Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
        (Scheme.Modules.pullback a.base).map
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (E.pullback x).obj).symm (sTop v)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (E.pullback x)).symm ≫
        (stackFiniteLocallyFree_trans E a).hom.hom =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback x').obj).symm (sTop v') := by
    have hpullMorph : (Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
          (Scheme.Modules.pullback a.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
              (E.pullback x).obj).symm (sTop v)) =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)).symm
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)) :=
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections
        a.base (E.pullback x).obj (sTop v)).symm
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).injective
    have e1 := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      (f := (((Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
          (Scheme.Modules.pullback a.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
              (E.pullback x).obj).symm (sTop v))) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (E.pullback x)).symm))
      (p := (stackFiniteLocallyFree_trans E a).hom.hom)
    have e2 := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      (f := ((Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
          (Scheme.Modules.pullback a.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
              (E.pullback x).obj).symm (sTop v))))
      (p := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (E.pullback x)).symm)
    rw [← Category.assoc, ← Category.assoc]
    refine e1.trans ?_
    refine (congrArg (fun t => (stackFiniteLocallyFree_trans E a).hom.hom.app ⊤ t) e2).trans ?_
    refine (congrArg (fun t => (stackFiniteLocallyFree_trans E a).hom.hom.app ⊤
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (E.pullback x)).symm).app ⊤
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)) t))) hpullMorph).trans ?_
    have hsymm : (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj))
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback x).obj)).symm
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) =
        a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v) :=
      Equiv.apply_symm_apply _ _
    rw [Equiv.apply_symm_apply]
    refine (congrArg (fun t => (stackFiniteLocallyFree_trans E a).hom.hom.app ⊤
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
        (E.pullback x)).symm).app ⊤ t)) hsymm).trans ?_
    have htransApp' : (stackFiniteLocallyFree_trans E a).hom.hom.app ⊤
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (E.pullback x)).symm).app ⊤
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))) = sTop v' := by
      have e1 := AlgebraicGeometry.Scheme.Modules.Hom.app_apply
        (stackFiniteLocallyFree_trans E a).hom.hom ⊤
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (E.pullback x)).symm).app ⊤
          (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v)))
      have e2 := AlgebraicGeometry.Scheme.Modules.Hom.app_apply
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (E.pullback x)).symm) ⊤
        (a.base.pullbackSections (E.pullback x).obj ⊤ (sTop v))
      refine e1.trans ?_
      refine (congrArg (fun t => (stackFiniteLocallyFree_trans E a).hom.hom.val.app
        (op ⊤) t) e2).trans ?_
      exact htransApp
    exact htransApp'
  have hfinal : eHom v' =
      (finiteLocallyFree_trivialPullbackIso a.base).inv ≫
        (FiniteLocallyFreeSheaf.pullback a.base).map (eHom v) ≫
        (stackFiniteLocallyFree_trans E a).hom := by
    have hev : ∀ w : bundle.total.toSchPseudofunctor.CoGrothendieck, (eHom w).hom =
        (InvertibleSheaf.trivialObjIsoUnit
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w).base).hom ≫
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj w)).obj).symm
            (sTop w) := fun w => rfl
    apply ObjectProperty.hom_ext
    apply (cancel_epi (InvertibleSheaf.trivialObjIsoUnit
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).inv).mp
    simp only [ObjectProperty.FullSubcategory.comp_hom, hev,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      finiteLocallyFree_trivialPullbackIso_inv_hom, pullbackTrivialObjIso_eq_unitIso,
      Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
      Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp_assoc]
    have hc1 : (InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).inv ≫
        (InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
          (sTop v') =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
        (sTop v') := Iso.inv_hom_id_assoc _ _
    have hc2 : (InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).inv ≫
        (InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj).symm
          (sTop v) =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)).obj).symm
        (sTop v) := Iso.inv_hom_id_assoc _ _
    refine hc1.trans ?_
    refine hmorph.symm.trans ?_
    exact (congrArg (fun t => (Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
      (Scheme.Modules.pullback a.base).map t ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (E.pullback x)).symm ≫
      (stackFiniteLocallyFree_trans E a).hom.hom) hc2).symm
  exact hfinal

end ProjectiveCompletionData

end HodgeAtoms.Stack
