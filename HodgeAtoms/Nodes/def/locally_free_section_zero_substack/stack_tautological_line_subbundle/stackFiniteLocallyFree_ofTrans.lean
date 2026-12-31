module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_restrictOfTrans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.private_helpers
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section CartesianConstructor


/-- The presheaf of modules on the big fppf site of `Z` assembled from test-point finite locally
free sheaves `obj` and coherent transition isomorphisms `trans`. -/
def stackFiniteLocallyFree_presheafOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    PresheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj where
  obj y := (obj y.unop).obj.val.obj (op ⊤)
  map {y y'} f :=
    ModuleCat.semilinearMapAddEquiv _ _ _ (stackFiniteLocallyFree_restrictOfTrans obj trans f.unop)
  map_id y := by
    apply ModuleCat.hom_ext
    ext s
    exact stackFiniteLocallyFree_restrictOfTrans_id obj trans trans_id y.unop s
  map_comp {y y' y''} f g := by
    apply ModuleCat.hom_ext
    ext s
    exact stackFiniteLocallyFree_restrictOfTrans_comp obj trans trans_comp g.unop f.unop s

end CartesianConstructor

section CartesianConstructor


/-- The presheaf of modules assembled from coherent test-point transition isomorphisms is an
fppf sheaf. -/
theorem stackFiniteLocallyFree_isSheafOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    Presheaf.IsSheaf
      ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      (stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp).presheaf := by
  let G : (Z.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
    (stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp).presheaf ⋙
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
    (obj y).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}
  have hQ_sheaf : Presieve.IsSheaf (Scheme.fppfTopology.over y.base) Q :=
    Presieve.isSheaf_of_le _ (fun _ _ hS => Scheme.fppfTopology_le_fpqcTopology _ hS)
      (Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology (obj y).obj)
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
    { toFun := fun s =>
        ((trans b).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y))).app ⊤ s
      invFun := fun s =>
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y)).symm ≫ (trans b).hom.hom).app ⊤ s
      left_inv := fun s => by
        have hcomp : ((trans b).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y))) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y)).symm ≫ (trans b).hom.hom) = 𝟙 _ := by
          rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact congrArg (fun α => α.hom) (trans b).inv_hom_id
        exact (congrArg (fun (φ : (obj w).obj ⟶ (obj w).obj) => φ.app ⊤ s) hcomp)
      right_inv := fun s => by
        have h2 : (trans b).hom.hom ≫ (trans b).inv.hom = 𝟙 _ :=
          congrArg (fun α => α.hom) (trans b).hom_inv_id
        have hcomp : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y)).symm ≫ (trans b).hom.hom) ≫
            ((trans b).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (obj y))) = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc (trans b).hom.hom, h2, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
        exact (congrArg (fun (φ : (Scheme.Modules.pullback b.base).obj (obj y).obj ⟶
            (Scheme.Modules.pullback b.base).obj (obj y).obj) => φ.app ⊤ s) hcomp) }
  have hiso_nat : ∀ {w₁ w₂ : Z.toSchPseudofunctor.CoGrothendieck} (b₁ : w₁ ⟶ y) (b₂ : w₂ ⟶ y)
      (d : w₁ ⟶ w₂) (hd : d ≫ b₂ = b₁) (s : G.obj (op w₂)),
      isoAt b₁ (G.map d.op s) =
        Q.map (Over.homMk d.base (by change d.base ≫ b₂.base = b₁.base; rw [← hd]; rfl) :
          Over.mk b₁.base ⟶ Over.mk b₂.base).op (isoAt b₂ s) := by
    intro w₁ w₂ b₁ b₂ d hd s
    subst hd
    let α : (Scheme.Modules.pullback b₂.base).obj (obj y).obj ⟶ (obj w₂).obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b₂.base (obj y)).symm ≫ (trans b₂).hom.hom
    let β : (Scheme.Modules.pullback d.base).obj (obj w₂).obj ⟶ (obj w₁).obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj d.base (obj w₂)).symm ≫ (trans d).hom.hom
    let γ_inv : (obj w₁).obj ⟶ (Scheme.Modules.pullback (d ≫ b₂).base).obj (obj y).obj :=
      (trans (d ≫ b₂)).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d ≫ b₂).base (obj y))
    have hmor : (Scheme.Modules.pullback d.base).map α ≫ β ≫ γ_inv =
        (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj := by
      have hcomp :
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d ≫ b₂).base (obj y)).symm ≫
            (trans (d ≫ b₂)).hom.hom =
          (Scheme.Modules.pullbackComp d.base b₂.base).inv.app (obj y).obj ≫
            (Scheme.Modules.pullback d.base).map α ≫ β := by
        rw [trans_comp d b₂]
        change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d.base ≫ b₂.base) (obj y)).symm ≫
            (((FiniteLocallyFreeSheaf.pullbackComp d.base b₂.base).inv.app (obj y)).hom ≫
              ((FiniteLocallyFreeSheaf.pullback d.base).map (trans b₂).hom).hom) ≫
              (trans d).hom.hom = _
        rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
        simp only [α, β, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
      have h1 := congrArg (fun k =>
        (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫ k ≫ γ_inv) hcomp
      have hcancel : (trans (d ≫ b₂)).hom.hom ≫ (trans (d ≫ b₂)).inv.hom = 𝟙 _ :=
        congrArg (fun k => k.hom) (trans (d ≫ b₂)).hom_inv_id
      have hL : (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d ≫ b₂).base (obj y)).symm ≫
            (trans (d ≫ b₂)).hom.hom) ≫ γ_inv =
          (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj := by
        dsimp only [γ_inv]
        calc
          _ = (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d ≫ b₂).base (obj y)).symm ≫
              ((trans (d ≫ b₂)).hom.hom ≫ (trans (d ≫ b₂)).inv.hom) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (d ≫ b₂).base (obj y)) := by
            simp only [Category.assoc]
          _ = (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj := by
            rw [hcancel, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hR : (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫
          ((Scheme.Modules.pullbackComp d.base b₂.base).inv.app (obj y).obj ≫
            (Scheme.Modules.pullback d.base).map α ≫ β) ≫ γ_inv =
          (Scheme.Modules.pullback d.base).map α ≫ β ≫ γ_inv := by
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      exact (hR.symm.trans h1.symm).trans hL
    let t : Γ((Scheme.Modules.pullback b₂.base).obj (obj y).obj, ⊤) := isoAt b₂ s
    have hs : α.app ⊤ t = s := (isoAt b₂).left_inv s
    have hnat_sec := Scheme.Hom.pullbackSections_naturality d.base
      ((Scheme.Modules.pullback b₂.base).obj (obj y).obj) ⊤ α t
    have hLHS_eq : isoAt (d ≫ b₂) (G.map d.op s) =
        γ_inv.app ⊤ (β.app ⊤ (d.base.pullbackSections (obj w₂).obj ⊤ s)) := rfl
    have hRHS_eq : Q.map (Over.homMk d.base (by change d.base ≫ b₂.base = (d ≫ b₂).base; rfl) :
        Over.mk (d ≫ b₂).base ⟶ Over.mk b₂.base).op (isoAt b₂ s) =
        ((Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj).app ⊤
          (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y).obj) ⊤ t) := by
      have h1 := Scheme.Modules.bigSectionsRestrict_apply (obj y).obj
        (Over.homMk d.base rfl : Over.mk (d ≫ b₂).base ⟶ Over.mk b₂.base) t
      have h2 : (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫
          (Scheme.Modules.pullbackCongr (rfl : d.base ≫ b₂.base = (d ≫ b₂).base)).hom.app (obj y).obj =
          (Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj :=
        Category.comp_id _
      exact h1.trans (congrArg (fun φ => φ.app ⊤ (d.base.pullbackSections _ ⊤ t)) h2)
    rw [hLHS_eq, hRHS_eq, ← hs, ← hnat_sec]
    have happ := congrArg (fun φ => φ.app ⊤ (d.base.pullbackSections _ ⊤ t)) hmor
    simp only [Scheme.Modules.Hom.comp_app] at happ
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
    rw [hb_nat]
    have hs : isoAt (𝟙 y) s = s_base := (isoAt (𝟙 y)).apply_symm_apply s_base
    rw [hs]
    let f_b : Over.mk b.base ⟶ Over.mk (𝟙 y.base) := Over.homMk b.base (Category.comp_id _)
    have hf_b : S_base.arrows f_b := ⟨w, b, 𝟙 w.base, hb, (Category.id_comp b.base).symm⟩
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
  rw [← hnat_f, hs' (liftHom T) (hlift_mem hf)]
  exact (H.isAmalgamation hx_base f hf).symm

end CartesianConstructor

section CartesianConstructor


theorem stackFiniteLocallyFree_pullbackIsoOfTrans_naturality {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    (y : Z.toSchPseudofunctor.CoGrothendieck) {w w' : (Over y)ᵒᵖ} (f : w ⟶ w') :
    (stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp).map
        ((Over.forget y).map f.unop).op ≫
        (ModuleCat.restrictScalars _).map
          ((trans w'.unop.hom).inv.hom.val.app (op ⊤) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w'.unop.hom.base (obj y))).val.app (op ⊤)) =
      ((trans w.unop.hom).inv.hom.val.app (op ⊤) ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y))).val.app (op ⊤)) ≫
        (obj y).obj.bigPresheaf.map
          ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map f.unop).op := by
  apply ModuleCat.hom_ext
  ext s
  let d : w'.unop.left ⟶ w.unop.left := f.unop.left
  let b₂ : w.unop.left ⟶ y := w.unop.hom
  let b₁ : w'.unop.left ⟶ y := w'.unop.hom
  have hd : d ≫ b₂ = b₁ := Over.w f.unop
  let α : (Scheme.Modules.pullback b₂.base).obj (obj y).obj ⟶ (obj w.unop.left).obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b₂.base (obj y)).symm ≫ (trans b₂).hom.hom
  let α_inv : (obj w.unop.left).obj ⟶ (Scheme.Modules.pullback b₂.base).obj (obj y).obj :=
    (trans b₂).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b₂.base (obj y))
  let β : (Scheme.Modules.pullback d.base).obj (obj w.unop.left).obj ⟶ (obj w'.unop.left).obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj d.base (obj w.unop.left)).symm ≫ (trans d).hom.hom
  let γ_inv : (obj w'.unop.left).obj ⟶ (Scheme.Modules.pullback b₁.base).obj (obj y).obj :=
    (trans b₁).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b₁.base (obj y))
  have hs : α.app ⊤ (α_inv.app ⊤ s) = s := by
    have hcomp : α_inv ≫ α = 𝟙 _ := by
      dsimp only [α_inv, α]
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (fun k => k.hom) (trans b₂).inv_hom_id
    exact congrArg (fun φ => φ.app ⊤ s) hcomp
  have hmor_gen : ∀ {u₁ u₂ : Z.toSchPseudofunctor.CoGrothendieck}
      (k₁ : u₁ ⟶ y) (k₂ : u₂ ⟶ y) (m : u₁ ⟶ u₂) (hm : m ≫ k₂ = k₁),
      (Scheme.Modules.pullback m.base).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k₂.base (obj y)).symm ≫ (trans k₂).hom.hom) ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj m.base (obj u₂)).symm ≫ (trans m).hom.hom) ≫
        ((trans k₁).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k₁.base (obj y))) =
      (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj ≫
        (Scheme.Modules.pullbackCongr (congrArg Pseudofunctor.CoGrothendieck.Hom.base hm)).hom.app (obj y).obj := by
    intro u₁ u₂ k₁ k₂ m hm
    subst hm
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
    let α' : (Scheme.Modules.pullback k₂.base).obj (obj y).obj ⟶ (obj u₂).obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k₂.base (obj y)).symm ≫ (trans k₂).hom.hom
    let β' : (Scheme.Modules.pullback m.base).obj (obj u₂).obj ⟶ (obj u₁).obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj m.base (obj u₂)).symm ≫ (trans m).hom.hom
    let γ_inv' : (obj u₁).obj ⟶ (Scheme.Modules.pullback (m ≫ k₂).base).obj (obj y).obj :=
      (trans (m ≫ k₂)).inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ k₂).base (obj y))
    have hcomp :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ k₂).base (obj y)).symm ≫
          (trans (m ≫ k₂)).hom.hom =
        (Scheme.Modules.pullbackComp m.base k₂.base).inv.app (obj y).obj ≫
          (Scheme.Modules.pullback m.base).map α' ≫ β' := by
      rw [trans_comp m k₂]
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m.base ≫ k₂.base) (obj y)).symm ≫
          (((FiniteLocallyFreeSheaf.pullbackComp m.base k₂.base).inv.app (obj y)).hom ≫
            ((FiniteLocallyFreeSheaf.pullback m.base).map (trans k₂).hom).hom) ≫
            (trans m).hom.hom = _
      rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
      simp only [α', β', Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    have h1 := congrArg (fun k =>
      (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj ≫ k ≫ γ_inv') hcomp
    have hcancel : (trans (m ≫ k₂)).hom.hom ≫ (trans (m ≫ k₂)).inv.hom = 𝟙 _ :=
      congrArg (fun k => k.hom) (trans (m ≫ k₂)).hom_inv_id
    have hL : (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ k₂).base (obj y)).symm ≫
          (trans (m ≫ k₂)).hom.hom) ≫ γ_inv' =
        (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj := by
      dsimp only [γ_inv']
      calc
        _ = (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ k₂).base (obj y)).symm ≫
            ((trans (m ≫ k₂)).hom.hom ≫ (trans (m ≫ k₂)).inv.hom) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ k₂).base (obj y)) := by
          simp only [Category.assoc]
        _ = (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj := by
          rw [hcancel, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hR : (Scheme.Modules.pullbackComp m.base k₂.base).hom.app (obj y).obj ≫
        ((Scheme.Modules.pullbackComp m.base k₂.base).inv.app (obj y).obj ≫
          (Scheme.Modules.pullback m.base).map α' ≫ β') ≫ γ_inv' =
        (Scheme.Modules.pullback m.base).map α' ≫ β' ≫ γ_inv' := by
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    exact (hR.symm.trans h1.symm).trans hL
  have hmor := hmor_gen b₁ b₂ d hd
  let t : Γ((Scheme.Modules.pullback b₂.base).obj (obj y).obj, ⊤) := α_inv.app ⊤ s
  have hnat_sec := Scheme.Hom.pullbackSections_naturality d.base
    ((Scheme.Modules.pullback b₂.base).obj (obj y).obj) ⊤ α t
  have hLHS_eq :
      (((stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp).map
          ((Over.forget y).map f.unop).op ≫
        (ModuleCat.restrictScalars _).map
          ((trans w'.unop.hom).inv.hom.val.app (op ⊤) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w'.unop.hom.base (obj y))).val.app (op ⊤))).hom) s =
      γ_inv.app ⊤ (β.app ⊤ (d.base.pullbackSections (obj w.unop.left).obj ⊤ s)) := rfl
  have hRHS_eq :
      ((((trans w.unop.hom).inv.hom.val.app (op ⊤) ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y))).val.app (op ⊤)) ≫
        (obj y).obj.bigPresheaf.map
          ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map f.unop).op).hom) s =
      ((Scheme.Modules.pullbackComp d.base b₂.base).hom.app (obj y).obj ≫
        (Scheme.Modules.pullbackCongr (congrArg Pseudofunctor.CoGrothendieck.Hom.base hd)).hom.app (obj y).obj).app ⊤
        (d.base.pullbackSections ((Scheme.Modules.pullback b₂.base).obj (obj y).obj) ⊤ t) :=
    Scheme.Modules.bigSectionsRestrict_apply (obj y).obj
      ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map f.unop) t
  change (((stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp).map
          ((Over.forget y).map f.unop).op ≫
        (ModuleCat.restrictScalars _).map
          ((trans w'.unop.hom).inv.hom.val.app (op ⊤) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w'.unop.hom.base (obj y))).val.app (op ⊤))).hom) s =
      ((((trans w.unop.hom).inv.hom.val.app (op ⊤) ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y))).val.app (op ⊤)) ≫
        (obj y).obj.bigPresheaf.map
          ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map f.unop).op).hom) s
  rw [hLHS_eq, hRHS_eq, ← hs, ← hnat_sec]
  have happ := congrArg (fun φ => φ.app ⊤ (d.base.pullbackSections _ ⊤ t)) hmor
  simp only [Scheme.Modules.Hom.comp_app] at happ
  exact happ

end CartesianConstructor

section CartesianConstructor


/-- The canonical slice isomorphism identifying the restriction of
`stackFiniteLocallyFree_presheafOfTrans` to `Over y` with the big presheaf of `obj y`. -/
def stackFiniteLocallyFree_pullbackIsoOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    (PresheafOfModules.pushforward₀ (Over.forget y) _).obj
        (stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp) ≅
      (PresheafOfModules.pushforward₀ (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
        (obj y).obj.bigPresheaf :=
  PresheafOfModules.isoMk
    (fun w =>
      { hom := (trans w.unop.hom).inv.hom.val.app (op ⊤) ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y))).val.app (op ⊤)
        inv := (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y)).symm).val.app (op ⊤) ≫
          (trans w.unop.hom).hom.hom.val.app (op ⊤)
        hom_inv_id := by
          apply ModuleCat.hom_ext
          ext x
          have hcomp :
              ((trans w.unop.hom).inv.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y)) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y)).symm ≫
                (trans w.unop.hom).hom.hom) = 𝟙 _ := by
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            exact congrArg (fun α => α.hom) (trans w.unop.hom).inv_hom_id
          exact congrArg (fun (φ : (obj w.unop.left).obj ⟶ (obj w.unop.left).obj) =>
            (φ.val.app (op ⊤)) x) hcomp
        inv_hom_id := by
          apply ModuleCat.hom_ext
          ext x
          have h2 : (trans w.unop.hom).hom.hom ≫ (trans w.unop.hom).inv.hom = 𝟙 _ :=
            congrArg (fun α => α.hom) (trans w.unop.hom).hom_inv_id
          have hcomp :
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y)).symm ≫
                ((trans w.unop.hom).hom.hom ≫ (trans w.unop.hom).inv.hom) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj w.unop.hom.base (obj y))) = 𝟙 _ := by
            rw [h2, Category.id_comp, eqToHom_trans, eqToHom_refl]
          exact congrArg (fun (φ : (Scheme.Modules.pullback w.unop.hom.base).obj (obj y).obj ⟶
              (Scheme.Modules.pullback w.unop.hom.base).obj (obj y).obj) =>
            (φ.val.app (op ⊤)) x) hcomp })
    (fun {w w'} f =>
      stackFiniteLocallyFree_pullbackIsoOfTrans_naturality obj trans trans_id trans_comp y f)

end CartesianConstructor

section CartesianConstructor


/-- Assemble a `StackFiniteLocallyFreeModule Z` directly from test-point finite locally free
sheaves `obj` and coherent base-change transition isomorphisms `trans`. -/
def stackFiniteLocallyFree_ofTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    StackFiniteLocallyFreeModule Z where
  carrier :=
    ⟨stackFiniteLocallyFree_presheafOfTrans obj trans trans_id trans_comp,
      stackFiniteLocallyFree_isSheafOfTrans obj trans trans_id trans_comp⟩
  pullback := obj
  pullbackIso := stackFiniteLocallyFree_pullbackIsoOfTrans obj trans trans_id trans_comp

end CartesianConstructor

end HodgeAtoms.Stack
