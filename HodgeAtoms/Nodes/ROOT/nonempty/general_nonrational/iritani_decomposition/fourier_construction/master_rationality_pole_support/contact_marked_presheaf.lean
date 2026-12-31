module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Compatibility of restriction and inverse transition on an over-category. -/
theorem contact_sections_naturality {X Y Z : Scheme} (d : X ⟶ Y) (b : Y ⟶ Z)
    (a : X ⟶ Z) (h : d ≫ b = a)
    {M : Z.Modules} {N : Y.Modules} {P : X.Modules}
    (α : (Scheme.Modules.pullback b).obj M ≅ N)
    (β : (Scheme.Modules.pullback d).obj N ≅ P)
    (γ : (Scheme.Modules.pullback a).obj M ≅ P)
    (hc : (Scheme.Modules.pullbackComp d b).hom.app M ≫
      (Scheme.Modules.pullbackCongr h).hom.app M ≫ γ.hom =
      (Scheme.Modules.pullback d).map α.hom ≫ β.hom)
    (s : Γ(N, ⊤)) :
    γ.inv.app ⊤ (β.hom.app ⊤ (d.pullbackSections N ⊤ s)) =
      ((Scheme.Modules.pullbackComp d b).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M).app ⊤
        (d.pullbackSections _ ⊤ (α.inv.app ⊤ s)) := by
  have h' : β.hom ≫ γ.inv =
      (Scheme.Modules.pullback d).map α.inv ≫ (Scheme.Modules.pullbackComp d b).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M := by
    rw [← cancel_mono γ.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Category.assoc, hc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have he := congrArg (fun f => f.app ⊤ (d.pullbackSections N ⊤ s)) h'
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at he
  rw [← Scheme.Hom.pullbackSections_naturality]
  exact he

/-- Global sections on marked tests, with the comparison on every
slice and the change of comparison along an arbitrary arrow. -/
theorem contact_marked_presheaf {Q : StackInGroupoids.{0}}
    (Sec : Q.toSchPseudofunctor.CoGrothendieck → Type 0)
    (stable : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck}, (x ⟶ y) → Sec y → Nonempty (Sec x))
    (M : ∀ x : Q.toSchPseudofunctor.CoGrothendieck, Sec x → x.base.Modules)
    (c : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (_s : Sec x) (_t : Sec y),
      (Scheme.Modules.pullback k.base).obj (M y _t) ≅ M x _s)
    (hi : ∀ x s, (c (𝟙 x) s s).hom = (Scheme.Modules.pullbackId x.base).hom.app (M x s))
    (hc : ∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (l : y ⟶ z)
        (s : Sec x) (t : Sec y) (u : Sec z),
      (c (k ≫ l) s u).hom = (Scheme.Modules.pullbackComp k.base l.base).inv.app (M z u) ≫
        (Scheme.Modules.pullback k.base).map (c l t u).hom ≫ (c k s t).hom) :
    let P : ObjectProperty Q.toSchPseudofunctor.CoGrothendieck := fun x => Nonempty (Sec x)
    let B := Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor
    let R := (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)).obj
    ∃ N : PresheafOfModules.{0} (P.ι.op ⋙ R),
      ∃ e : ∀ x (s : Sec x),
        (PresheafOfModules.pushforward₀
          (P.lift (Over.forget x) (fun z => stable z.hom s)) _).obj N ≅
        (PresheafOfModules.pushforward₀ (Over.post B (X := x)) _).obj (M x s).bigPresheaf,
      ∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (b : z ⟶ x)
        (s : Sec x) (t : Sec y),
        (e y t).inv.app (op (Over.mk (b ≫ k))) ≫ (e x s).hom.app (op (Over.mk b)) =
        ((Scheme.Modules.pullbackComp b.base k.base).inv.app (M y t) ≫
          (Scheme.Modules.pullback b.base).map (c k s t).hom).val.app (op ⊤) := by
  classical
  intro P B R
  let m := fun x : P.FullSubcategory => Classical.choice (show Nonempty (Sec x.obj) from x.property)
  let A := fun x : P.FullSubcategory => M x.obj (m x)
  let r : ∀ {x y : P.FullSubcategory} (k : x ⟶ y),
      Γ(A y, ⊤) →ₛₗ[k.hom.base.appTop.hom] Γ(A x, ⊤) := fun {x y} k =>
    ((c k.hom (m x) (m y)).hom.val.app (op ⊤)).hom.comp (k.hom.base.pullbackSections (A y) ⊤)
  let N : PresheafOfModules.{0} (P.ι.op ⋙ R) :=
    { obj := fun x => (A x.unop).val.obj (op ⊤)
      map := fun f => ModuleCat.semilinearMapAddEquiv _ _ _ (r f.unop)
      map_id := by
        intro x
        apply ModuleCat.hom_ext
        ext s
        change (c (𝟙 x.unop.obj) (m x.unop) (m x.unop)).hom.app ⊤
          (Scheme.Hom.pullbackSections (𝟙 x.unop.obj.base) (A x.unop) ⊤ s) = s
        rw [hi]
        exact Scheme.Hom.pullbackSections_id _ _ _
      map_comp := by
        intro x y z f g
        apply ModuleCat.hom_ext
        ext s
        let k := g.unop.hom
        let l := f.unop.hom
        change (c (k ≫ l) (m z.unop) (m x.unop)).hom.app ⊤
          ((k.base ≫ l.base).pullbackSections (A x.unop) ⊤ s) = r g.unop (r f.unop s)
        rw [hc k l _ (m y.unop)]
        exact Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections k.base l.base
          (c l (m y.unop) (m x.unop)).hom (c k (m z.unop) (m y.unop)).hom ⊤ s }
  let mark := fun {x : Q.toSchPseudofunctor.CoGrothendieck} (s : Sec x) (z : Over x) =>
    m ⟨z.left, stable z.hom s⟩
  let C := fun {x : Q.toSchPseudofunctor.CoGrothendieck} (s : Sec x) (z : Over x) =>
    c z.hom (mark s z) s
  have hn (x) (s : Sec x) {z w : (Over x)ᵒᵖ} (f : z ⟶ w) :
      N.map ((P.lift (Over.forget x) (fun z => stable z.hom s)).map f.unop).op ≫
        (ModuleCat.restrictScalars _).map ((C s w.unop).inv.val.app (op ⊤)) =
      (C s z.unop).inv.val.app (op ⊤) ≫
        (M x s).bigPresheaf.map ((Over.post B (X := x)).map f.unop).op := by
    apply ModuleCat.hom_ext
    ext v
    let d := f.unop.left
    have H : ∀ {i j : Q.toSchPseudofunctor.CoGrothendieck}
        (u : i ⟶ j) (b : j ⟶ x) (a : i ⟶ x) (h : u ≫ b = a) (p : Sec i) (q : Sec j),
        (Scheme.Modules.pullbackComp u.base b.base).hom.app (M x s) ≫
          (Scheme.Modules.pullbackCongr (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)).hom.app (M x s) ≫
          (c a p s).hom = (Scheme.Modules.pullback u.base).map (c b q s).hom ≫ (c u p q).hom := by
      intro i j u b a h p q
      subst a
      rw [hc u b p q]
      simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
      change (Scheme.Modules.pullbackComp u.base b.base).hom.app (M x s) ≫ (𝟙 ((Scheme.Modules.pullback (u.base ≫ b.base)).obj (M x s))) ≫ (Scheme.Modules.pullbackComp u.base b.base).inv.app (M x s) ≫ _ = _
      rw [Category.id_comp, Iso.hom_inv_id_app_assoc]
    refine Eq.trans (contact_sections_naturality d.base z.unop.hom.base w.unop.hom.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base (Over.w f.unop)) (C s z.unop)
      (c d (mark s w.unop) (mark s z.unop)) (C s w.unop)
      (H d _ _ (Over.w f.unop) _ _) v) ?_
    exact (Scheme.Modules.bigSectionsRestrict_apply (M x s) ((Over.post B (X := x)).map f.unop)
      ((C s z.unop).inv.app ⊤ v)).symm
  let e := fun x (s : Sec x) => PresheafOfModules.isoMk
    (M₁ := (PresheafOfModules.pushforward₀
      (P.lift (Over.forget x) (fun z => stable z.hom s)) _).obj N)
    (M₂ := (PresheafOfModules.pushforward₀ (Over.post B (X := x)) _).obj (M x s).bigPresheaf)
    (fun z => ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).mapIso
      (C s z.unop).symm)) (fun _ _ f => hn x s f)
  refine ⟨N, e, ?_⟩
  intro x y z k b s t
  let p := mark s (Over.mk b)
  have h : (c (b ≫ k) p t).hom ≫ (c b p s).inv =
      (Scheme.Modules.pullbackComp b.base k.base).inv.app (M y t) ≫
        (Scheme.Modules.pullback b.base).map (c k s t).hom := by
    rw [hc b k p s]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun f => f.val.app (op ⊤)) h

end HodgeAtoms
