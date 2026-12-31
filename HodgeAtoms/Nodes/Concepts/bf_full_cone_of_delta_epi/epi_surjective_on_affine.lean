module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.AffineScheme

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Functor.EpiMono

public section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma hom_comp_val_app_apply_gamma {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (U : X.Opens) (m : Γ(M, U)) :
    ((f ≫ g).val.app (op U)) m =
      (g.val.app (op U)) ((f.val.app (op U)) m) :=
  Scheme.Modules.Hom.comp_val_app_apply f g U m

private lemma evaluation_obj_eq {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).obj M = M.val.obj (op U) := by
  simp only [SheafOfModules.evaluation, Functor.comp_obj, SheafOfModules.forget_obj,
    PresheafOfModules.evaluation_obj]

private lemma evaluation_map_eq {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) :
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).map φ = φ.val.app (op U) := by
  simp only [SheafOfModules.evaluation, Functor.comp_map, SheafOfModules.forget_map,
    PresheafOfModules.evaluation_map]

/-- The semilinear restriction map on global sections induced by a family of quasi-coherent
sheaves `obj` on test points of `Z` and coherent base-change transition isomorphisms `trans`. -/
private noncomputable def qcoh_restrictOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base.Modules)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (Scheme.Modules.pullback f.base).obj (obj y) ≅ obj y')
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    Γ(obj y, ⊤) →ₛₗ[f.base.appTop.hom] Γ(obj y', ⊤) where
  toFun s := ((trans f).hom.val.app (op ⊤)).hom (f.base.pullbackSections (obj y) ⊤ s)
  map_add' s s' := by
    change ((trans f).hom.val.app (op ⊤)).hom
        (f.base.pullbackSections (obj y) ⊤ (s + s')) =
      ((trans f).hom.val.app (op ⊤)).hom (f.base.pullbackSections (obj y) ⊤ s) +
        ((trans f).hom.val.app (op ⊤)).hom (f.base.pullbackSections (obj y) ⊤ s')
    rw [map_add (f.base.pullbackSections (obj y) ⊤) s s']
    exact map_add ((trans f).hom.val.app (op ⊤)).hom _ _
  map_smul' r s := by
    change ((trans f).hom.val.app (op ⊤)).hom
        (f.base.pullbackSections (obj y) ⊤ (r • s)) =
      f.base.appTop.hom r • ((trans f).hom.val.app (op ⊤)).hom
        (f.base.pullbackSections (obj y) ⊤ s)
    rw [map_smulₛₗ (f.base.pullbackSections (obj y) ⊤) r s]
    exact ((trans f).hom.val.app (op ⊤)).hom.map_smul (f.base.appTop.hom r)
      (f.base.pullbackSections (obj y) ⊤ s)

/-- The presheaf of modules on the big fppf site of `Z` assembled from quasi-coherent test-point
sheaves `obj` and coherent transition isomorphisms `trans`. -/
private noncomputable def qcoh_presheafOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base.Modules)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (Scheme.Modules.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (Scheme.Modules.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((Scheme.Modules.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (Scheme.Modules.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    PresheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj where
  obj y := (obj y.unop).val.obj (op ⊤)
  map {y y'} f :=
    ModuleCat.semilinearMapAddEquiv _ _ _ (qcoh_restrictOfTrans obj trans f.unop)
  map_id y := by
    apply ModuleCat.hom_ext
    ext s
    let g : y.unop.base ⟶ y.unop.base :=
      (show Pseudofunctor.CoGrothendieck.Hom y.unop y.unop from 𝟙 y.unop).base
    have hg : g = 𝟙 y.unop.base :=
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base y.unop
    change ((trans (𝟙 y.unop)).hom.val.app (op (⊤ : y.unop.base.Opens))).hom
      (Scheme.Hom.pullbackSections g (obj y.unop) ⊤ s) = s
    subst g
    rw [trans_id y.unop]
    rw [Iso.app_hom]
    have h := Scheme.Hom.pullbackSections_id (M := obj y.unop)
      (U := (⊤ : y.unop.base.Opens)) s
    rw [Scheme.Modules.Hom.app_apply] at h
    exact h
  map_comp {y y' y''} f g := by
    apply ModuleCat.hom_ext
    ext s
    have hcomp : ∀ {a b c : Z.toSchPseudofunctor.CoGrothendieck}
        (u : b ⟶ a) (v : c ⟶ b)
        (t : (obj a).val.obj (op ⊤)),
        qcoh_restrictOfTrans obj trans (v ≫ u) t =
          qcoh_restrictOfTrans obj trans v (qcoh_restrictOfTrans obj trans u t) := by
      intro a b c u v t
      change (((trans (v ≫ u)).hom.val.app (op (⊤ : c.base.Opens))).hom
          ((v ≫ u).base.pullbackSections (obj a) ⊤ t) : Γ(obj c, ⊤)) =
        (((trans v).hom.val.app (op (⊤ : c.base.Opens))).hom (v.base.pullbackSections (obj b) ⊤
          (((trans u).hom.val.app (op (⊤ : b.base.Opens))).hom
            (u.base.pullbackSections (obj a) ⊤ t))) : Γ(obj c, ⊤))
      rw [trans_comp v u]
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
      change (((trans v).hom.val.app (op (⊤ : c.base.Opens))).hom
        ((((Scheme.Modules.pullback v.base).map (trans u).hom).val.app (op (⊤ : c.base.Opens))).hom
          ((((Scheme.Modules.pullbackComp v.base u.base).inv.app (obj a)).val.app (op (⊤ : c.base.Opens))).hom
            ((v.base ≫ u.base).pullbackSections (obj a) ⊤ t))) : Γ(obj c, ⊤)) = _
      have hlemma := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections
        v.base u.base (trans u).hom (trans v).hom ⊤ t
      have hlm := hlemma
      simp only [Scheme.Modules.Hom.app_apply, hom_comp_val_app_apply_gamma,
        Scheme.Modules.Hom.comp_val_app_apply, Scheme.Hom.preimage_top] at hlm
      exact hlm
    exact hcomp f.unop g.unop s

/-- The presheaf assembled from coherent test-point transition isomorphisms is an fppf sheaf. -/
private theorem qcoh_isSheafOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base.Modules)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (Scheme.Modules.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (Scheme.Modules.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((Scheme.Modules.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (Scheme.Modules.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    [hQcoh : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, (obj y).IsQuasicoherent] :
    Presheaf.IsSheaf
      ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      (qcoh_presheafOfTrans obj trans trans_id trans_comp).presheaf := by
  let G : (Z.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
    (qcoh_presheafOfTrans obj trans trans_id trans_comp).presheaf ⋙
      CategoryTheory.forget AddCommGrpCat.{u}
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u})
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf
    (Precoverage.comap (forget Z.toSchPseudofunctor) Scheme.fppfTopology.toPrecoverage).toGrothendieck G
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  have factor_over : ∀ {w₁ w₂ w₃ : Z.toSchPseudofunctor.CoGrothendieck}
      (a : w₁ ⟶ w₃) (g : w₂ ⟶ w₃) (f : w₁.base ⟶ w₂.base) (_ : f ≫ g.base = a.base),
      ∃ b : w₁ ⟶ w₂, b.base = f ∧ b ≫ g = a := by
    intro w₁ w₂ w₃ a g f h
    let := Z.isGroupoid w₁.base
    let k := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map g.fiber
    let t := (Z.toSchPseudofunctor.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app w₃.fiber
    have e : (Z.toSchPseudofunctor.map a.base.op.toLoc).toFunctor.obj w₃.fiber =
        (Z.toSchPseudofunctor.map (f ≫ g.base).op.toLoc).toFunctor.obj w₃.fiber := by rw [h]
    let b : w₁ ⟶ w₂ := ⟨f, a.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
    refine ⟨b, rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    dsimp [b, k, t]
    simp
  intro z y a R hR x hx
  let Sy : Sieve y := (Sieve.generate R).pullback a
  let Q : (Over y.base)ᵒᵖ ⥤ Type u :=
    (obj y).bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}
  have hQ_sheaf : Presieve.IsSheaf (Scheme.fppfTopology.over y.base) Q := by
    haveI : (obj y).IsQuasicoherent := hQcoh y
    exact Presieve.isSheaf_of_le _ (fun _ _ hS => Scheme.fppfTopology_le_fpqcTopology _ hS)
      (Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology (obj y))
  let S_base : Sieve (Over.mk (𝟙 y.base)) :=
    (Sieve.overEquiv (Over.mk (𝟙 y.base))).symm
      (Sy.functorPushforward (forget Z.toSchPseudofunctor))
  have hS_base : S_base ∈ (Scheme.fppfTopology.over y.base) (Over.mk (𝟙 y.base)) := by
    apply GrothendieckTopology.overEquiv_symm_mem_over
    have hpp : Sy.functorPushforward (forget Z.toSchPseudofunctor) =
        ((Sieve.generate R).functorPushforward (forget Z.toSchPseudofunctor)).pullback a.base := by
      apply le_antisymm
      · rintro T f ⟨w, b, c, hb, rfl⟩
        exact ⟨w, b ≫ a, c, hb, Category.assoc _ _ _⟩
      · rintro T f ⟨v, g, c, hg, he⟩
        let w : Z.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y.fiber⟩
        let b : w ⟶ y := ⟨f, 𝟙 _⟩
        obtain ⟨d, _, hdg⟩ := factor_over (b ≫ a) g c he.symm
        refine ⟨w, b, 𝟙 T, ?_, by change f = 𝟙 T ≫ f; simp⟩
        change (Sieve.generate R) (b ≫ a)
        rw [← hdg]
        exact (Sieve.generate R).downward_closed hg d
    rw [hpp]
    have hR' : (Sieve.generate R).functorPushforward (forget Z.toSchPseudofunctor) ∈
        Scheme.fppfTopology ((forget Z.toSchPseudofunctor).obj z) := by
      simpa only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
        Sieve.generate_map_eq_functorPushforward] using hR
    exact Scheme.fppfTopology.pullback_stable a.base hR'
  let liftObj : ∀ T : Over y.base, Z.toSchPseudofunctor.CoGrothendieck :=
    fun T => ⟨T.left, (Z.toSchPseudofunctor.map T.hom.op.toLoc).toFunctor.obj y.fiber⟩
  let liftHom : ∀ T : Over y.base, liftObj T ⟶ y :=
    fun T => ⟨T.hom, 𝟙 _⟩
  have hlift_mem : ∀ {T : Over y.base} {f : T ⟶ Over.mk (𝟙 y.base)},
      S_base.arrows f → Sy.arrows (liftHom T) := by
    intro T f hf
    obtain ⟨w, b, c, hb, hcb⟩ := hf
    have hfl : f.left = T.hom := by simpa using Over.w f
    obtain ⟨d, _, hdb⟩ := factor_over (liftHom T) b c (hcb.symm.trans hfl)
    change Sy (liftHom T)
    rw [← hdb]
    exact Sy.downward_closed hb d
  let isoAt : ∀ {w : Z.toSchPseudofunctor.CoGrothendieck} (b : w ⟶ y),
      G.obj (op w) ≃ Q.obj (op (Over.mk b.base)) := fun {w} b =>
    { toFun := fun s => (trans b).inv.val.app (op ⊤) s
      invFun := fun s => (trans b).hom.val.app (op ⊤) s
      left_inv := fun s => by
        change (trans b).hom.val.app (op (⊤ : w.base.Opens))
          ((trans b).inv.val.app (op (⊤ : w.base.Opens)) s) = s
        have h := (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv (trans b)
          (⊤ : w.base.Opens)).right_inv s
        simpa [AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_apply,
          AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_symm_apply,
          Scheme.Modules.Hom.app_apply] using h
      right_inv := fun s => by
        change (trans b).inv.val.app (op (⊤ : w.base.Opens))
          ((trans b).hom.val.app (op (⊤ : w.base.Opens)) s) = s
        have h := (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv (trans b)
          (⊤ : w.base.Opens)).left_inv s
        simpa [AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_apply,
          AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_symm_apply,
          Scheme.Modules.Hom.app_apply] using h }
  have hiso_nat : ∀ {w₁ w₂ : Z.toSchPseudofunctor.CoGrothendieck} (b₁ : w₁ ⟶ y) (b₂ : w₂ ⟶ y)
      (d : w₁ ⟶ w₂) (hd : d ≫ b₂ = b₁) (s : G.obj (op w₂)),
      isoAt b₁ (G.map d.op s) =
        Q.map (Over.homMk d.base (by change d.base ≫ b₂.base = b₁.base; rw [← hd]; rfl) :
          Over.mk b₁.base ⟶ Over.mk b₂.base).op (isoAt b₂ s) := by
    intro w₁ w₂ b₁ b₂ d hd s
    subst hd
    let α : (Scheme.Modules.pullback b₂.base).obj (obj y) ⟶ obj w₂ := (trans b₂).hom
    let β : (Scheme.Modules.pullback d.base).obj (obj w₂) ⟶ obj w₁ := (trans d).hom
    let γ_inv : obj w₁ ⟶ (Scheme.Modules.pullback (d ≫ b₂).base).obj (obj y) :=
      (trans (d ≫ b₂)).inv
    let t : Γ((Scheme.Modules.pullback b₂.base).obj (obj y), ⊤) := isoAt b₂ s
    have hs : α.val.app (op (⊤ : w₂.base.Opens)) t = s := (isoAt b₂).left_inv s
    have hnat_sec :
        ((Scheme.Modules.pullback d.base).map α).val.app (op ⊤)
            (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y)) ⊤ t) =
          d.base.pullbackSections (obj w₂) ⊤ (α.val.app (op ⊤) t) := by
      simpa only [Scheme.Modules.Hom.app_apply, Scheme.Hom.preimage_top] using
        (Scheme.Hom.pullbackSections_naturality d.base
          ((Scheme.Modules.pullback b₂.base).obj (obj y)) ⊤ α t)
    have hmor : (Scheme.Modules.pullback d.base).map α ≫ β ≫ γ_inv =
        (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y) := by
      have hcomp : (trans (d ≫ b₂)).hom =
          (Scheme.Modules.pullbackComp d.base b₂.base).inv.app (obj y) ≫
            (Scheme.Modules.pullback d.base).map α ≫ β := by
        rw [trans_comp d b₂]
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, α, β,
          Category.assoc]
      have h := congrArg (fun k =>
        (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y) ≫ k ≫ γ_inv) hcomp
      have h' : (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y) =
          (Scheme.Modules.pullback d.base).map α ≫ β ≫ γ_inv := by
        simpa [γ_inv, Category.assoc] using h
      exact h'.symm
    have hLHS_eq : isoAt (d ≫ b₂) (G.map d.op s) =
        γ_inv.val.app (op ⊤) (β.val.app (op ⊤) (d.base.pullbackSections (obj w₂) ⊤ s)) := rfl
    have hRHS_eq : Q.map (Over.homMk d.base (by change d.base ≫ b₂.base = (d ≫ b₂).base; rfl) :
          Over.mk (d ≫ b₂).base ⟶ Over.mk b₂.base).op (isoAt b₂ s) =
        ((Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y)).val.app (op ⊤)
          (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y)) ⊤ t) := by
      change (obj y).bigSectionsRestrict
          (Over.homMk d.base rfl : Over.mk (d ≫ b₂).base ⟶ Over.mk b₂.base) t = _
      rw [Scheme.Modules.bigSectionsRestrict_apply, Scheme.Modules.Hom.app_apply]
      have h2 : (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y) ≫
          (Scheme.Modules.pullbackCongr (rfl : d.base ≫ b₂.base = (d ≫ b₂).base)).hom.app (obj y) =
          (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y) := Category.comp_id _
      exact congrArg (fun φ =>
        φ.val.app (op ⊤) (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y)) ⊤ t)) h2
    rw [hLHS_eq, hRHS_eq, ← hs, ← hnat_sec]
    have happ := congrArg (fun φ =>
      φ.val.app (op ⊤) (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y)) ⊤ t)) hmor
    simp only [hom_comp_val_app_apply_gamma] at happ
    exact happ
  let x_base : Presieve.FamilyOfElements Q S_base.arrows :=
    fun {T} f hf => isoAt (liftHom T) (x (liftHom T) (hlift_mem hf))
  have hx_base : x_base.Compatible := by
    intro T₁ T₂ T' g₁ g₂ f₁ f₂ hf₁ hf₂ hgf
    have hg1 : g₁.left ≫ T₁.hom = T'.hom := Over.w g₁
    have hg2 : g₂.left ≫ T₂.hom = T'.hom := Over.w g₂
    obtain ⟨d₁, hd₁_base, hd₁⟩ := factor_over (liftHom T') (liftHom T₁) g₁.left hg1
    obtain ⟨d₂, hd₂_base, hd₂⟩ := factor_over (liftHom T') (liftHom T₂) g₂.left hg2
    have h1 : Q.map g₁.op (x_base f₁ hf₁) =
        isoAt (liftHom T') (G.map d₁.op (x (liftHom T₁) (hlift_mem hf₁))) := by
      have hg1_eq : (Over.homMk d₁.base (by change d₁.base ≫ T₁.hom = T'.hom; rw [hd₁_base]; exact hg1) :
          Over.mk T'.hom ⟶ Over.mk T₁.hom) = g₁ := by
        ext; exact hd₁_base
      rw [← hg1_eq]
      exact (hiso_nat (liftHom T') (liftHom T₁) d₁ hd₁ _).symm
    have h2 : Q.map g₂.op (x_base f₂ hf₂) =
        isoAt (liftHom T') (G.map d₂.op (x (liftHom T₂) (hlift_mem hf₂))) := by
      have hg2_eq : (Over.homMk d₂.base (by change d₂.base ≫ T₂.hom = T'.hom; rw [hd₂_base]; exact hg2) :
          Over.mk T'.hom ⟶ Over.mk T₂.hom) = g₂ := by
        ext; exact hd₂_base
      rw [← hg2_eq]
      exact (hiso_nat (liftHom T') (liftHom T₂) d₂ hd₂ _).symm
    rw [h1, h2]
    congr 1
    exact hx d₁ d₂ (hlift_mem hf₁) (hlift_mem hf₂) (hd₁.trans hd₂.symm)
  have H := hQ_sheaf S_base hS_base
  let s_base : Q.obj (op (Over.mk (𝟙 y.base))) := H.amalgamate x_base hx_base
  let s : G.obj (op y) := (isoAt (𝟙 y)).symm s_base
  have hamalg : ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (b : w ⟶ y) (hb : Sy.arrows b),
      G.map b.op s = x b hb := by
    intro w b hb
    apply (isoAt b).injective
    have hb_nat := hiso_nat b (𝟙 y) b (Category.comp_id b) s
    have hs : isoAt (𝟙 y) s = s_base := (isoAt (𝟙 y)).apply_symm_apply s_base
    let f_b : Over.mk b.base ⟶ Over.mk (𝟙 y.base) := Over.homMk b.base (Category.comp_id _)
    have hf_b : S_base.arrows f_b := ⟨w, b, 𝟙 w.base, hb, (Category.id_comp b.base).symm⟩
    have hb_nat' : isoAt b (G.map b.op s) = Q.map f_b.op s_base := by
      have hid : (show Pseudofunctor.CoGrothendieck.Hom y y from 𝟙 y).base = 𝟙 y.base :=
        Pseudofunctor.CoGrothendieck.categoryStruct_id_base y
      simp only [hid] at hb_nat
      rw [hs] at hb_nat
      refine hb_nat.trans ?_
      exact congrArg (fun φ : Over.mk b.base ⟶ Over.mk (𝟙 y.base) =>
        Q.map φ.op s_base) (Over.homMk_eta f_b _)
    rw [hb_nat']
    have hm := H.isAmalgamation hx_base f_b hf_b
    change Q.map f_b.op s_base = x_base f_b hf_b at hm
    rw [hm]
    dsimp only [x_base]
    obtain ⟨u, hu_base, hu⟩ := factor_over b (liftHom (Over.mk b.base)) (𝟙 w.base) (Category.id_comp _)
    have hnat_u := hiso_nat b (liftHom (Over.mk b.base)) u hu (x (liftHom (Over.mk b.base)) (hlift_mem hf_b))
    have hu_id : (Over.homMk u.base (by change u.base ≫ b.base = b.base; rw [hu_base, Category.id_comp]) :
        Over.mk b.base ⟶ Over.mk b.base) = 𝟙 (Over.mk b.base) := by
      ext; exact hu_base
    have hnat_u' :
        isoAt b (G.map u.op (x (liftHom (Over.mk b.base)) (hlift_mem hf_b))) =
          isoAt (liftHom (Over.mk b.base)) (x (liftHom (Over.mk b.base)) (hlift_mem hf_b)) := by
      refine hnat_u.trans ?_
      rw [hu_id, op_id]
      exact congrArg (fun φ : Q.obj (op (Over.mk b.base)) ⟶ Q.obj (op (Over.mk b.base)) =>
        φ (isoAt (liftHom (Over.mk b.base)) (x (liftHom (Over.mk b.base)) (hlift_mem hf_b))))
        (Q.map_id (op (Over.mk b.base)))
    refine hnat_u'.symm.trans ?_
    congr 1
    have hcompat := hx u (𝟙 w) (hlift_mem hf_b) hb (hu.trans (Category.id_comp b).symm)
    simpa only [op_id, G.map_id, types_id_apply] using hcompat
  refine ⟨s, fun {w} b hb => hamalg w b hb, fun s' hs' => ?_⟩
  apply (isoAt (𝟙 y)).injective
  rw [(isoAt (𝟙 y)).apply_symm_apply]
  apply H.isSeparatedFor.ext
  intro T f hf
  have hfl : f.left = T.hom := by simpa using Over.w f
  have hnat_f := hiso_nat (liftHom T) (𝟙 y) (liftHom T) (Category.comp_id _) s'
  have hf_eq : (Over.homMk (liftHom T).base (Category.comp_id _) :
      Over.mk T.hom ⟶ Over.mk (𝟙 y.base)) = f := by
    ext; exact hfl.symm
  rw [hf_eq] at hnat_f
  refine hnat_f.symm.trans ?_
  rw [hs' (liftHom T) (hlift_mem hf)]
  dsimp only [x_base]
  exact (H.isAmalgamation hx_base f hf).symm

/-- The section identification at a test point `y`, from the carrier of `M` to global sections of
the scheme realization `M.pullback y`. -/
private noncomputable def flfSectionIso {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    M.carrier.val.obj (op y) ≅ (M.pullback y).obj.val.obj (op ⊤) :=
  (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso (M.pullbackIso y) ≪≫
    (SheafOfModules.evaluation y.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId y.base).app (M.pullback y).obj)

/-- The underlying module-level form of the test-point transition isomorphism. -/
private noncomputable def flfTransMod {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).obj (M.pullback y).obj ≅ (M.pullback y').obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso (stackFiniteLocallyFree_trans M f)

private theorem flfTransMod_hom {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (flfTransMod M f).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans M f).hom.hom := by
  simp [flfTransMod]

private theorem flfTransMod_comm {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).map ((stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
        (flfTransMod M₁ f).hom =
      (flfTransMod M₀ f).hom ≫ (stackFiniteLocallyFree_pullbackHom δ y').hom := by
  rw [flfTransMod_hom, flfTransMod_hom]
  have h := congrArg (fun φ :
      (FiniteLocallyFreeSheaf.pullback f.base).obj (M₀.pullback y) ⟶ M₁.pullback y' => φ.hom)
    (stackFiniteLocallyFree_pullbackHom_trans (M₀ := M₀) (M₁ := M₁) δ f)
  simp only [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom] at h
  rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h
  have h' := congrArg (fun k =>
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)).symm ≫ k) h
  simpa [Category.assoc, eqToHom_trans_assoc, eqToHom_refl] using h'

private theorem flfTransMod_id {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    (flfTransMod M (𝟙 y)).hom =
      (Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj := by
  rw [flfTransMod_hom]
  have h := congrArg (fun e : (FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj (M.pullback y) ≅
      M.pullback y => e.hom.hom) (stackFiniteLocallyFree_trans_id M y)
  have hsame : ((FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y)).hom.hom =
      ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app (M.pullback y)).hom := rfl
  rw [hsame, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom] at h
  rw [h]
  simp [Category.assoc, eqToHom_trans_assoc, eqToHom_refl]

private theorem flfTransMod_comp {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    (flfTransMod M (f ≫ g)).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (M.pullback y).obj ≫
        (Scheme.Modules.pullback f.base).map (flfTransMod M g).hom ≫
        (flfTransMod M f).hom := by
  rw [flfTransMod_hom, flfTransMod_hom, flfTransMod_hom]
  have h := congrArg (fun e : (FiniteLocallyFreeSheaf.pullback (f ≫ g).base).obj (M.pullback y) ≅
      M.pullback y'' => e.hom.hom) (stackFiniteLocallyFree_trans_comp M f g)
  change (stackFiniteLocallyFree_trans M (f ≫ g)).hom.hom =
    (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y)).hom ≫
      ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).hom).hom) ≫
      (stackFiniteLocallyFree_trans M f).hom.hom at h
  rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom] at h
  have h' := congrArg (fun k =>
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (M.pullback y)).symm ≫ k) h
  simpa [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id_app_assoc, Functor.map_comp, eqToHom_map] using h'

/-- The carrier section identification is compatible with a carrier morphism `δ`. -/
private theorem flfSectionIso_pullbackHom {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (s : M₀.carrier.val.obj (op y)) :
    ((flfSectionIso M₁ y).hom.hom ((δ.val.app (op y)) s)) =
      ((stackFiniteLocallyFree_pullbackHom δ y).hom.val.app (op ⊤))
        ((flfSectionIso M₀ y).hom.hom s) := by
  let X : Over y := Over.mk (𝟙 y)
  let eX := (PresheafOfModules.evaluation _ (op X)).mapIso (M₀.pullbackIso y)
  let s' : Γ((Scheme.Modules.pullback (𝟙 y.base)).obj (M₀.pullback y).obj, ⊤) := eX.hom s
  have hid1 : (show Pseudofunctor.CoGrothendieck.Hom y y from 𝟙 y).base = 𝟙 y.base :=
    Pseudofunctor.CoGrothendieck.categoryStruct_id_base y
  have h₁ := stackFiniteLocallyFree_pullbackHom_arrowApp δ (𝟙 y) s'
  simp only [hid1] at h₁
  have hs' : (M₀.pullbackIso y).inv.app (op X) s' = s := by
    change eX.inv s' = s
    exact Iso.hom_inv_id_apply eX s
  have h₁' := h₁
  rw [hs'] at h₁'
  have hmap : ((Scheme.Modules.pullback (𝟙 y.base)).map
      (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤) s' =
      (M₁.pullbackIso y).hom.app (op X) ((δ.val.app (op y)) s) := by
    have h := Scheme.Modules.Hom.app_apply
      ((Scheme.Modules.pullback (𝟙 y.base)).map
        (stackFiniteLocallyFree_pullbackHom δ y).hom)
      (⊤ : y.base.Opens) s'
    exact h.symm.trans h₁'
  have hnat := (Scheme.Modules.pullbackId y.base).hom.naturality
    (stackFiniteLocallyFree_pullbackHom δ y).hom
  have hcancel0 :
      ((Scheme.Modules.pullbackId y.base).hom.app (M₀.pullback y).obj).val.app (op ⊤) s' =
      (flfSectionIso M₀ y).hom.hom s := by
    rfl
  have hresult :
      ((Scheme.Modules.pullbackId y.base).hom.app (M₁.pullback y).obj).val.app (op ⊤)
        ((M₁.pullbackIso y).hom.app (op X) ((δ.val.app (op y)) s)) =
      ((stackFiniteLocallyFree_pullbackHom δ y).hom.val.app (op ⊤))
        ((flfSectionIso M₀ y).hom.hom s) := by
    have h' := congrArg (fun φ :
        (Scheme.Modules.pullback (𝟙 y.base)).obj (M₀.pullback y).obj ⟶
          (M₁.pullback y).obj => φ.val.app (op ⊤) s') hnat
    simp only [hom_comp_val_app_apply_gamma,
      Scheme.Modules.Hom.comp_val_app_apply] at h'
    simp only [Functor.id_map] at h'
    rw [hmap, hcancel0] at h'
    exact h'
  change ((Scheme.Modules.pullbackId y.base).hom.app (M₁.pullback y).obj).val.app (op ⊤)
      ((M₁.pullbackIso y).hom.app (op X) ((δ.val.app (op y)) s)) = _
  exact hresult

/-- The scheme-level cokernel of the pointwise pullback of `δ`. -/
private noncomputable abbrev Q_obj {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    (y : Z.toSchPseudofunctor.CoGrothendieck) : y.base.Modules :=
  CategoryTheory.Limits.cokernel (stackFiniteLocallyFree_pullbackHom δ y).hom

/-- The transition isomorphism for the pointwise cokernel family. -/
private noncomputable def Q_trans {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).obj (Q_obj δ y) ≅ Q_obj δ y' := by
  letI : (Scheme.Modules.pullback f.base).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f.base).isLeftAdjoint
  exact CategoryTheory.Limits.PreservesCokernel.iso (Scheme.Modules.pullback f.base)
      (stackFiniteLocallyFree_pullbackHom δ y).hom ≪≫
    CategoryTheory.Limits.cokernel.mapIso
      ((Scheme.Modules.pullback f.base).map (stackFiniteLocallyFree_pullbackHom δ y).hom)
      (stackFiniteLocallyFree_pullbackHom δ y').hom
      (flfTransMod M₀ f) (flfTransMod M₁ f) (flfTransMod_comm δ f)

private theorem Q_trans_hom_spec {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).map (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
        (Q_trans δ f).hom =
      (flfTransMod M₁ f).hom ≫ cokernel.π (stackFiniteLocallyFree_pullbackHom δ y').hom := by
  letI : (Scheme.Modules.pullback f.base).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f.base).isLeftAdjoint
  change (Scheme.Modules.pullback f.base).map
        (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
      (CategoryTheory.Limits.PreservesCokernel.iso (Scheme.Modules.pullback f.base)
          (stackFiniteLocallyFree_pullbackHom δ y).hom ≪≫
        CategoryTheory.Limits.cokernel.mapIso
          ((Scheme.Modules.pullback f.base).map (stackFiniteLocallyFree_pullbackHom δ y).hom)
          (stackFiniteLocallyFree_pullbackHom δ y').hom
          (flfTransMod M₀ f) (flfTransMod M₁ f) (flfTransMod_comm δ f)).hom = _
  rw [Iso.trans_hom]
  rw [CategoryTheory.Limits.PreservesCokernel.π_iso_hom_assoc]
  rw [CategoryTheory.Limits.cokernel.mapIso_hom]
  change cokernel.π ((Scheme.Modules.pullback f.base).map
      (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
      cokernel.map ((Scheme.Modules.pullback f.base).map
        (stackFiniteLocallyFree_pullbackHom δ y).hom)
        (stackFiniteLocallyFree_pullbackHom δ y').hom
        (flfTransMod M₀ f).hom (flfTransMod M₁ f).hom _ = _
  simp only [CategoryTheory.Limits.cokernel.map, CategoryTheory.Limits.cokernel.π_desc]

private theorem Q_trans_id {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    Q_trans δ (𝟙 y) = (Scheme.Modules.pullbackId y.base).app (Q_obj δ y) := by
  let f : y ⟶ y := 𝟙 y
  change Q_trans δ f = (Scheme.Modules.pullbackId y.base).app (Q_obj δ y)
  apply Iso.ext
  letI : (Scheme.Modules.pullback f.base).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f.base).isLeftAdjoint
  let p := (Scheme.Modules.pullback f.base).map
    (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
  have hp : Epi p := by infer_instance
  apply (cancel_epi p).mp
  rw [Q_trans_hom_spec δ f]
  change (flfTransMod M₁ f).hom ≫
      cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom =
    p ≫ (Scheme.Modules.pullbackId y.base).hom.app (Q_obj δ y)
  have hnat := (Scheme.Modules.pullbackId y.base).hom.naturality
    (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
  have hnat' : (Scheme.Modules.pullback f.base).map
        (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
        (Scheme.Modules.pullbackId y.base).hom.app (Q_obj δ y) =
      (Scheme.Modules.pullbackId y.base).hom.app ((M₁.pullback y).obj) ≫
        cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom := by
    change (Scheme.Modules.pullback (𝟙 y.base)).map
        (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
        (Scheme.Modules.pullbackId y.base).hom.app
          (cokernel (stackFiniteLocallyFree_pullbackHom δ y).hom) =
      (Scheme.Modules.pullbackId y.base).hom.app (M₁.pullback y).obj ≫
        (𝟭 y.base.Modules).map
          (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
    exact hnat
  have hid : (flfTransMod M₁ f).hom =
      (Scheme.Modules.pullbackId y.base).hom.app (M₁.pullback y).obj := by
    simpa [f] using flfTransMod_id M₁ y
  rw [hid]
  exact hnat'.symm

private theorem Q_trans_comp {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    Q_trans δ (f ≫ g) =
      ((Scheme.Modules.pullbackComp f.base g.base).symm.app (Q_obj δ y) ≪≫
        (Scheme.Modules.pullback f.base).mapIso (Q_trans δ g)) ≪≫ Q_trans δ f := by
  apply Iso.ext
  letI : (Scheme.Modules.pullback (f ≫ g).base).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g).base).isLeftAdjoint
  let p := (Scheme.Modules.pullback (f ≫ g).base).map
    (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
  have hp : Epi p := by infer_instance
  apply (cancel_epi p).mp
  rw [Q_trans_hom_spec δ (f ≫ g)]
  let A := (Scheme.Modules.pullbackComp f.base g.base).symm.app (Q_obj δ y)
  let B := (Scheme.Modules.pullback f.base).mapIso (Q_trans δ g)
  let C := Q_trans δ f
  have hhom : (((A ≪≫ B) ≪≫ C).hom) =
      A.hom ≫ (Scheme.Modules.pullback f.base).map (Q_trans δ g).hom ≫
        (Q_trans δ f).hom := by
    change (A.hom ≫ B.hom) ≫ C.hom = _
    change A.hom ≫ ((Scheme.Modules.pullback f.base).mapIso (Q_trans δ g)).hom ≫
      (Q_trans δ f).hom = _
    rfl
  rw [hhom]
  have hA : A.hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (Q_obj δ y) := by
    simp [A, Iso.symm_hom]
  rw [hA]
  have hnatA := (Scheme.Modules.pullbackComp f.base g.base).inv.naturality
    (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
  have hnatA' : p ≫ (Scheme.Modules.pullbackComp f.base g.base).inv.app (Q_obj δ y) =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app ((M₁.pullback y).obj) ≫
        (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullback g.base).map
            (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)) := by
    change (Scheme.Modules.pullback (f.base ≫ g.base)).map
        (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) ≫
        (Scheme.Modules.pullbackComp f.base g.base).inv.app
          (cokernel (stackFiniteLocallyFree_pullbackHom δ y).hom) =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (M₁.pullback y).obj ≫
        (Scheme.Modules.pullback f.base).map
          ((Scheme.Modules.pullback g.base).map
            (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom))
    exact hnatA
  rw [← Category.assoc, hnatA']
  simp only [Category.assoc]
  have hmap1 := (Scheme.Modules.pullback f.base).map_comp
    ((Scheme.Modules.pullback g.base).map
      (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom))
    (Q_trans δ g).hom
  have hmap1' : (Scheme.Modules.pullback f.base).map
        ((Scheme.Modules.pullback g.base).map
          (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)) ≫
        (Scheme.Modules.pullback f.base).map (Q_trans δ g).hom =
      (Scheme.Modules.pullback f.base).map
        (((Scheme.Modules.pullback g.base).map
          (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)) ≫
            (Q_trans δ g).hom) := hmap1.symm
  conv_rhs => enter [2]; rw [← Category.assoc]
  rw [hmap1']
  rw [Q_trans_hom_spec δ g]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [Q_trans_hom_spec δ f]
  rw [flfTransMod_comp M₁ f g]
  simp only [Category.assoc]

/-- The canonical projection from `M₁.carrier` to the pointwise cokernel sheaf. -/
private noncomputable def cokerSheaf {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier) :
    SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)) := by
  letI : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, (Q_obj δ y).IsQuasicoherent :=
    fun y => AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel
      (stackFiniteLocallyFree_pullbackHom δ y).hom
  exact ⟨qcoh_presheafOfTrans (Q_obj δ) (Q_trans δ) (Q_trans_id δ) (Q_trans_comp δ),
    qcoh_isSheafOfTrans (Q_obj δ) (Q_trans δ) (Q_trans_id δ) (Q_trans_comp δ)⟩

private noncomputable def cokerProj {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier) :
    M₁.carrier ⟶ cokerSheaf δ where
  val :=
    { app := fun yop =>
        let y : Z.toSchPseudofunctor.CoGrothendieck := yop.unop
        (flfSectionIso M₁ y).hom ≫ (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤)
      naturality := by
        intro X Y f
        cases X with
        | op y =>
          cases Y with
          | op y' =>
            apply ModuleCat.hom_ext
            ext s
            let g : y' ⟶ y := f.unop
            have hf : f = g.op := by simp [g]
            rw [hf]
            change ((cokernel.π (stackFiniteLocallyFree_pullbackHom δ y').hom).val.app (op ⊤))
                ((flfSectionIso M₁ y').hom.hom
                  ((M₁.carrier.val.map g.op).hom s)) =
              (Q_trans δ g).hom.val.app (op ⊤) (g.base.pullbackSections (Q_obj δ y) ⊤
                ((cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤)
                  ((flfSectionIso M₁ y).hom.hom s)))
            let u : Γ((M₁.pullback y).obj, ⊤) := (flfSectionIso M₁ y).hom.hom s
            let v : Γ(Q_obj δ y, ⊤) :=
              (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤) u
            have hPGS : ∀ (t : Γ((M₁.pullback y).obj, ⊤)),
                (Stacks.AlgebraicGeometry.pullbackGlobalSections g.base (M₁.pullback y).obj).hom t =
                  g.base.pullbackSections (M₁.pullback y).obj ⊤ t := by
              intro t
              exact (congrArg (fun ψ => ψ.hom t)
                (Stacks.AlgebraicGeometry.pullbackGlobalSections_eq_unit g.base (M₁.pullback y).obj)).trans
                (Scheme.Hom.pullbackSections_apply g.base (M₁.pullback y).obj ⊤ t).symm
            have hcompat := stackFiniteLocallyFree_pullback_trans_compat M₁ g s
            have hcompat' : (flfSectionIso M₁ y').hom.hom
                  ((M₁.carrier.val.map g.op).hom s) =
                (flfTransMod M₁ g).hom.val.app (op ⊤)
                  (g.base.pullbackSections (M₁.pullback y).obj ⊤ u) := by
              rw [flfTransMod_hom]
              simp only [flfSectionIso, Iso.app_hom, hPGS, Scheme.Modules.Hom.app_apply,
                hom_comp_val_app_apply_gamma, Scheme.Modules.Hom.comp_val_app_apply,
                eqToIso, u, Category.assoc] at hcompat ⊢
              exact hcompat
            change ((cokernel.π (stackFiniteLocallyFree_pullbackHom δ y').hom).val.app (op ⊤))
                ((flfSectionIso M₁ y').hom.hom
                  ((M₁.carrier.val.map g.op).hom s)) =
              (Q_trans δ g).hom.val.app (op ⊤) (g.base.pullbackSections (Q_obj δ y) ⊤ v)
            rw [hcompat']
            have hnatπ : ((Scheme.Modules.pullback g.base).map
                  (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)).val.app (op ⊤)
                  (g.base.pullbackSections (M₁.pullback y).obj ⊤ u) =
                g.base.pullbackSections (Q_obj δ y) ⊤
                  ((cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤) u) := by
              exact (Scheme.Modules.Hom.app_apply
                ((Scheme.Modules.pullback g.base).map
                  (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom))
                (⊤ : y'.base.Opens)
                (g.base.pullbackSections (M₁.pullback y).obj ⊤ u)).symm.trans
                ((Scheme.Hom.pullbackSections_naturality g.base (M₁.pullback y).obj ⊤
                  (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom) u).trans
                  (congrArg (g.base.pullbackSections (Q_obj δ y) ⊤)
                    (Scheme.Modules.Hom.app_apply
                      (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
                      (⊤ : y.base.Opens) u)))
            have hspec := Q_trans_hom_spec δ g
            have hspec_z := congrArg (fun φ =>
              φ.val.app (op ⊤)
                (g.base.pullbackSections (M₁.pullback y).obj ⊤ u)) hspec
            simp only [hom_comp_val_app_apply_gamma] at hspec_z
            have hleft : ((Scheme.Modules.pullback g.base).map
                  (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)).val.app (op ⊤)
                  (g.base.pullbackSections (M₁.pullback y).obj ⊤ u) =
                g.base.pullbackSections (Q_obj δ y) ⊤ v := hnatπ
            have hfinal : (Q_trans δ g).hom.val.app (op ⊤) (g.base.pullbackSections (Q_obj δ y) ⊤ v) =
                (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y').hom).val.app (op ⊤)
                  ((flfTransMod M₁ g).hom.val.app (op ⊤)
                    (g.base.pullbackSections (M₁.pullback y).obj ⊤ u)) := by
              have h' := hspec_z
              rw [hleft] at h'
              exact h'
            exact hfinal.symm }

private theorem delta_comp_cokerProj {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier) :
    δ ≫ cokerProj δ = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  cases X with
  | op y =>
    apply ModuleCat.hom_ext
    ext s
    let u₀ : Γ((M₀.pullback y).obj, ⊤) := (flfSectionIso M₀ y).hom.hom s
    have hflf := flfSectionIso_pullbackHom δ y s
    have hproj : (cokerProj δ).val.app (op y) ((δ.val.app (op y)) s) =
        (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤)
          ((flfSectionIso M₁ y).hom.hom ((δ.val.app (op y)) s)) := rfl
    have hzero : (cokerProj δ).val.app (op y) ((δ.val.app (op y)) s) = 0 := by
      rw [hproj, hflf]
      have hcond := CategoryTheory.Limits.cokernel.condition
        (stackFiniteLocallyFree_pullbackHom δ y).hom
      have hcond_app := congrArg (fun φ :
          (M₀.pullback y).obj ⟶ Q_obj δ y => φ.val.app (op ⊤) u₀) hcond
      simp only [hom_comp_val_app_apply_gamma] at hcond_app
      change (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤)
        ((stackFiniteLocallyFree_pullbackHom δ y).hom.val.app (op ⊤) u₀) = 0
      exact hcond_app
    have h0 : (0 : M₀.carrier ⟶ cokerSheaf δ).val.app (op y) s = 0 := rfl
    have hval : ((δ ≫ cokerProj δ).val.app (op y)) s =
        (cokerProj δ).val.app (op y) ((δ.val.app (op y)) s) := rfl
    rw [hval]
    exact hzero.trans h0.symm

/-- The scheme-level cokernel of the pointwise pullback of `δ` is a sheaf of modules whose
canonical projection vanishes after `δ`. -/
theorem stackFiniteLocallyFree_epi_surjective_on_affine
    {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (δ : M₀.carrier ⟶ M₁.carrier) [Epi δ]
    (y : Z.toSchPseudofunctor.CoGrothendieck) [IsAffine y.base] :
    Function.Surjective (δ.val.app (op y)) := by
  have hzero : cokerProj δ = 0 := by
    apply Epi.left_cancellation (f := δ) (cokerProj δ) 0
    rw [delta_comp_cokerProj δ, comp_zero]
  have hcoker : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck)
      (s : M₁.carrier.val.obj (op y)),
      (cokerProj δ).val.app (op y) s = 0 := by
    intro y s
    have h0 : (0 : M₁.carrier ⟶ cokerSheaf δ).val.app (op y) s = 0 := rfl
    have h := congrArg (fun φ : M₁.carrier ⟶ cokerSheaf δ => φ.val.app (op y) s) hzero
    exact h.trans h0
  intro s
  let u : Γ((M₁.pullback y).obj, ⊤) := (flfSectionIso M₁ y).hom.hom s
  have hpi :
      (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).app
        (⊤ : y.base.Opens) u = 0 := by
    have h := hcoker y s
    change ((cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom).val.app (op ⊤))
      ((flfSectionIso M₁ y).hom.hom s) = 0 at h
    exact (Scheme.Modules.Hom.app_apply
      (cokernel.π (stackFiniteLocallyFree_pullbackHom δ y).hom)
      (⊤ : y.base.Opens) ((flfSectionIso M₁ y).hom.hom s)).symm.trans h
  have hmem : u ∈ LinearMap.range
      ((Scheme.Modules.sectionsFunctor (⊤ : y.base.Opens)).map
        (stackFiniteLocallyFree_pullbackHom δ y).hom).hom := by
    have h := congrArg (AlgebraicGeometry.Scheme.Modules.sectionsCokernelEquiv
      (stackFiniteLocallyFree_pullbackHom δ y).hom
      (AlgebraicGeometry.isAffineOpen_top y.base)) hpi
    rw [map_zero] at h
    have hπ := AlgebraicGeometry.Scheme.Modules.sectionsCokernelEquiv_π_app
      (stackFiniteLocallyFree_pullbackHom δ y).hom
      (AlgebraicGeometry.isAffineOpen_top y.base) u
    exact (Submodule.Quotient.mk_eq_zero
      (LinearMap.range ((Scheme.Modules.sectionsFunctor (⊤ : y.base.Opens)).map
        (stackFiniteLocallyFree_pullbackHom δ y).hom).hom)).mp (hπ.symm.trans h)
  obtain ⟨a_top, ha_top⟩ := hmem
  have ha_top' : (stackFiniteLocallyFree_pullbackHom δ y).hom.val.app (op ⊤) a_top = u := by
    change ((Scheme.Modules.sectionsFunctor (⊤ : y.base.Opens)).map
      (stackFiniteLocallyFree_pullbackHom δ y).hom).hom a_top = u
    exact ha_top
  let a : M₀.carrier.val.obj (op y) := (flfSectionIso M₀ y).inv.hom a_top
  have ha : (flfSectionIso M₀ y).hom.hom a = a_top := by
    change (flfSectionIso M₀ y).hom.hom ((flfSectionIso M₀ y).inv.hom a_top) = a_top
    exact Iso.inv_hom_id_apply (flfSectionIso M₀ y) a_top
  refine ⟨a, ?_⟩
  have heq : (flfSectionIso M₁ y).hom.hom ((δ.val.app (op y)) a) =
      (flfSectionIso M₁ y).hom.hom s := by
    rw [flfSectionIso_pullbackHom δ y a]
    rw [ha, ha_top']
  have hinj : Function.Injective (flfSectionIso M₁ y).hom.hom := by
    intro x z hxz
    have hx := Iso.hom_inv_id_apply (flfSectionIso M₁ y) x
    have hz := Iso.hom_inv_id_apply (flfSectionIso M₁ y) z
    rw [← hx, ← hz, hxz]
  exact hinj heq

end HodgeAtoms.Stack
