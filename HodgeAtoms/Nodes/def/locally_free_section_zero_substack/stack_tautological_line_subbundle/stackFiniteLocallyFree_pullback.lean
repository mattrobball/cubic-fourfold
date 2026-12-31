module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section CartesianConstructor


theorem stackFiniteLocallyFree_pullback_isSheaf {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (F : StackFiniteLocallyFreeModule Y) :
    Presheaf.IsSheaf
      ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map p) _).obj
        F.carrier.val).presheaf := by
  let mp := Pseudofunctor.CoGrothendieck.map p
  let G : (Z.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
    ((PresheafOfModules.pushforward₀ mp _).obj F.carrier.val).presheaf ⋙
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
    (F.pullback (mp.obj y)).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}
  have hQ_sheaf : Presieve.IsSheaf (Scheme.fppfTopology.over y.base) Q :=
    Presieve.isSheaf_of_le _ (fun _ _ hS => Scheme.fppfTopology_le_fpqcTopology _ hS)
      (Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology (F.pullback (mp.obj y)).obj)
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
    { toFun := fun s => ((F.pullbackIso (mp.obj y)).hom.app (op (Over.mk (mp.map b)))).hom s
      invFun := fun s => ((F.pullbackIso (mp.obj y)).inv.app (op (Over.mk (mp.map b)))).hom s
      left_inv := fun s =>
        congrArg (fun α => (α.app (op (Over.mk (mp.map b)))).hom s)
          (F.pullbackIso (mp.obj y)).hom_inv_id
      right_inv := fun s =>
        congrArg (fun α => (α.app (op (Over.mk (mp.map b)))).hom s)
          (F.pullbackIso (mp.obj y)).inv_hom_id }
  have hiso_nat : ∀ {w₁ w₂ : Z.toSchPseudofunctor.CoGrothendieck} (b₁ : w₁ ⟶ y) (b₂ : w₂ ⟶ y)
      (d : w₁ ⟶ w₂) (hd : d ≫ b₂ = b₁) (s : G.obj (op w₂)),
      isoAt b₁ (G.map d.op s) =
        Q.map (Over.homMk d.base (by change d.base ≫ b₂.base = b₁.base; rw [← hd]; rfl) :
          Over.mk b₁.base ⟶ Over.mk b₂.base).op (isoAt b₂ s) := by
    intro w₁ w₂ b₁ b₂ d hd s
    let fY : Over.mk (mp.map b₁) ⟶ Over.mk (mp.map b₂) :=
      Over.homMk (mp.map d) (by dsimp; rw [← mp.map_comp, hd])
    have hnat := (F.pullbackIso (mp.obj y)).hom.naturality fY.op
    exact congrArg (fun φ => φ.hom s) hnat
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


theorem stackFiniteLocallyFree_pullback_iso_naturality {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (F : StackFiniteLocallyFreeModule Y)
    (y : Z.toSchPseudofunctor.CoGrothendieck) {w w' : (Over y)ᵒᵖ} (f : w ⟶ w') :
    let mp := Pseudofunctor.CoGrothendieck.map p
    F.carrier.val.map (mp.map ((Over.forget y).map f.unop)).op ≫
      (ModuleCat.restrictScalars _).map
        ((F.pullbackIso (mp.obj y)).hom.app (op (Over.mk (mp.map w'.unop.hom)))) =
      ((F.pullbackIso (mp.obj y)).hom.app (op (Over.mk (mp.map w.unop.hom)))) ≫
        (F.pullback (mp.obj y)).obj.bigPresheaf.map
          ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map f.unop).op := by
  let mp := Pseudofunctor.CoGrothendieck.map p
  let fY : Over.mk (mp.map w'.unop.hom) ⟶ Over.mk (mp.map w.unop.hom) :=
    Over.homMk (mp.map f.unop.left) (by dsimp; rw [← mp.map_comp, Over.w])
  exact (F.pullbackIso (mp.obj y)).hom.naturality fY.op

end CartesianConstructor

section CartesianConstructor


/-- Pullback of a `StackFiniteLocallyFreeModule Y` along a morphism of stacks `p : Z ⟶ Y`. -/
def stackFiniteLocallyFree_pullback {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (F : StackFiniteLocallyFreeModule Y) :
    StackFiniteLocallyFreeModule Z where
  carrier :=
    ⟨(PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map p) _).obj F.carrier.val,
      stackFiniteLocallyFree_pullback_isSheaf p F⟩
  pullback y := F.pullback ((Pseudofunctor.CoGrothendieck.map p).obj y)
  pullbackIso y := by
    let mp := Pseudofunctor.CoGrothendieck.map p
    exact PresheafOfModules.isoMk
      (fun w =>
        { hom := (F.pullbackIso (mp.obj y)).hom.app (op (Over.mk (mp.map w.unop.hom)))
          inv := (F.pullbackIso (mp.obj y)).inv.app (op (Over.mk (mp.map w.unop.hom)))
          hom_inv_id := by
            have h := congrArg (fun α => α.app (op (Over.mk (mp.map w.unop.hom))))
              (F.pullbackIso (mp.obj y)).hom_inv_id
            exact h
          inv_hom_id := by
            have h := congrArg (fun α => α.app (op (Over.mk (mp.map w.unop.hom))))
              (F.pullbackIso (mp.obj y)).inv_hom_id
            exact h })
      (fun {w w'} f => stackFiniteLocallyFree_pullback_iso_naturality p F y f)

end CartesianConstructor

end HodgeAtoms.Stack
