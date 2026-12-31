module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v' v u' u w w'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

private lemma isSheaf_arrows {J : GrothendieckTopology C} [F.IsPrestack J] {U : C}
    (x x' : F.obj ⟨op U⟩) {L : Type w} (W : L → C) (b : ∀ l, W l ⟶ U)
    (hcov : Sieve.ofArrows W b ∈ J U)
    (ψ : ∀ l, (F.map (b l).op.toLoc).toFunctor.obj x ⟶ (F.map (b l).op.toLoc).toFunctor.obj x')
    (hψ : ∀ (l₁ l₂ : L) (Y : C) (k₁ : Y ⟶ W l₁) (k₂ : Y ⟶ W l₂) (g : Y ⟶ U)
      (h₁ : k₁ ≫ b l₁ = g) (h₂ : k₂ ≫ b l₂ = g),
      pullHom (ψ l₁) k₁ g g h₁ h₁ = pullHom (ψ l₂) k₂ g g h₂ h₂) :
    ∃! θ : x ⟶ x', ∀ l, (F.map (b l).op.toLoc).toFunctor.map θ = ψ l := by
  let φ := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv F b (M := x) (N := x') ⟨ψ, by
    intro l₁ l₂ Z k₁ k₂ h
    exact hψ l₁ l₂ Z.left k₁.left k₂.left Z.hom (Over.w k₁) (Over.w k₂)⟩
  obtain ⟨θ, hθ, hu⟩ := ((F.fullyFaithfulToDescentData b hcov).map_bijective x x').existsUnique φ
  refine ⟨θ, fun l => congrArg (fun f => f.hom l) hθ, fun θ' h => hu θ' ?_⟩
  apply Pseudofunctor.DescentData.Hom.ext
  funext l
  exact h l

set_option backward.isDefEq.respectTransparency false in
private lemma pullHom_cocone {U : C} {x x' : F.obj ⟨op U⟩} {p q : F.Grothendieck} (a : p ⟶ q)
    (b : op U ⟶ p.base) (c : (F.map b.toLoc).toFunctor.obj x ⟶ p.fiber)
    (c' : (F.map b.toLoc).toFunctor.obj x' ⟶ p.fiber)
    (d : op U ⟶ q.base) (e : (F.map d.toLoc).toFunctor.obj x ⟶ q.fiber)
    (e' : (F.map d.toLoc).toFunctor.obj x' ⟶ q.fiber) [IsIso c'] [IsIso e'] [IsIso a.fiber]
    (h : ((⟨b, c⟩ : Pseudofunctor.Grothendieck.Hom ⟨op U, x⟩ p) :
        (⟨op U, x⟩ : F.Grothendieck) ⟶ p) ≫ a = ⟨d, e⟩)
    (h' : ((⟨b, c'⟩ : Pseudofunctor.Grothendieck.Hom ⟨op U, x'⟩ p) :
        (⟨op U, x'⟩ : F.Grothendieck) ⟶ p) ≫ a = ⟨d, e'⟩)
    (hd : a.base.unop ≫ b.unop = d.unop) :
    pullHom (F := F) (f₁ := b.unop) (f₂ := b.unop) (c ≫ inv c') a.base.unop d.unop d.unop hd hd =
      e ≫ inv e' := by
  obtain ⟨hb, h₁⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1 h
  obtain ⟨_, h₂⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1 h'
  replace hb : b ≫ a.base = d := hb
  subst hb
  replace h₁ : (F.mapComp b.toLoc a.base.toLoc).hom.toNatTrans.app x ≫
      (F.map a.base.toLoc).toFunctor.map c ≫ a.fiber = e := (Category.id_comp _).symm.trans h₁
  replace h₂ : (F.mapComp b.toLoc a.base.toLoc).hom.toNatTrans.app x' ≫
      (F.map a.base.toLoc).toFunctor.map c' ≫ a.fiber = e' := (Category.id_comp _).symm.trans h₂
  have hc : c ≫ inv c' ≫ c' = c := by rw [IsIso.inv_hom_id, Category.comp_id]
  change (F.mapComp' b.toLoc a.base.toLoc (b.toLoc ≫ a.base.toLoc) rfl).hom.toNatTrans.app x ≫
    (F.map a.base.toLoc).toFunctor.map (c ≫ inv c') ≫
      (F.mapComp' b.toLoc a.base.toLoc (b.toLoc ≫ a.base.toLoc) rfl).inv.toNatTrans.app x' = _
  refine (IsIso.eq_comp_inv (C := F.obj ⟨q.base⟩) e').2 ?_
  subst h₁ h₂
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  have e₁ : (F.mapComp b.toLoc a.base.toLoc).inv.toNatTrans.app x' ≫
      (F.mapComp b.toLoc a.base.toLoc).hom.toNatTrans.app x' = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  have e₂ : (F.map a.base.toLoc).toFunctor.map (c ≫ inv c') ≫
      (F.map a.base.toLoc).toFunctor.map c' = (F.map a.base.toLoc).toFunctor.map c := by
    rw [← Functor.map_comp, Category.assoc, hc]
  rw [Category.assoc, Category.assoc]
  erw [reassoc_of% e₁]
  rw [reassoc_of% e₂]

/-- Let `F` be a groupoid-valued prestack and let `x, x'` be objects over `U`. Two cocones from
`x` and from `x'` to one diagram in the Grothendieck category of `F`, with the same arrows of
test objects, differ by a unique arrow `x ⟶ x'` over `U`, if these arrows cover `U` and any two
of them that agree on a test object are compared in the diagram there. -/
@[blueprint "prestack_cocone_descend_hom"]
theorem prestack_cocone_existsUnique_hom (J : GrothendieckTopology C) [F.IsPrestack J]
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : C} (x x' : F.obj ⟨op U⟩)
    {L : Type w} [Category.{w'} L] (E : L ⥤ F.Grothendieck)
    (b : ∀ l, op U ⟶ (E.obj l).base)
    (c : ∀ l, (F.map (b l).toLoc).toFunctor.obj x ⟶ (E.obj l).fiber)
    (c' : ∀ l, (F.map (b l).toLoc).toFunctor.obj x' ⟶ (E.obj l).fiber)
    (hc : ∀ {l m : L} (a : l ⟶ m),
      ((⟨b l, c l⟩ : Pseudofunctor.Grothendieck.Hom ⟨op U, x⟩ (E.obj l)) :
        (⟨op U, x⟩ : F.Grothendieck) ⟶ E.obj l) ≫ E.map a = ⟨b m, c m⟩)
    (hc' : ∀ {l m : L} (a : l ⟶ m),
      ((⟨b l, c' l⟩ : Pseudofunctor.Grothendieck.Hom ⟨op U, x'⟩ (E.obj l)) :
        (⟨op U, x'⟩ : F.Grothendieck) ⟶ E.obj l) ≫ E.map a = ⟨b m, c' m⟩)
    (hcov : Sieve.ofArrows (fun l => (E.obj l).base.unop) (fun l => (b l).unop) ∈ J U)
    (hover : ∀ (l₁ l₂ : L) (Y : C) (k₁ : Y ⟶ (E.obj l₁).base.unop) (k₂ : Y ⟶ (E.obj l₂).base.unop),
      k₁ ≫ (b l₁).unop = k₂ ≫ (b l₂).unop →
      ∃ (m : L) (a₁ : l₁ ⟶ m) (a₂ : l₂ ⟶ m) (j : Y ⟶ (E.obj m).base.unop),
        j ≫ (E.map a₁).base.unop = k₁ ∧ j ≫ (E.map a₂).base.unop = k₂) :
    ∃! θ : x ⟶ x', ∀ l, (F.map (b l).toLoc).toFunctor.map θ ≫ c' l = c l := by
  have iso {V : Cᵒᵖ} {p q : F.obj ⟨V⟩} (f : p ⟶ q) : IsIso f :=
    have := hF V; inferInstance
  let ψ (l : L) : (F.map (b l).unop.op.toLoc).toFunctor.obj x ⟶
      (F.map (b l).unop.op.toLoc).toFunctor.obj x' := c l ≫ inv (c' l)
  have key {l m : L} (a : l ⟶ m) (h) :
      pullHom (ψ l) (E.map a).base.unop (b m).unop (b m).unop h h = ψ m := by
    exact pullHom_cocone (E.map a) (b l) (c l) (c' l) (b m) (c m) (c' m) (hc a) (hc' a) h
  have := isSheaf_arrows (J := J) x x' (fun l => (E.obj l).base.unop) (fun l => (b l).unop) hcov ψ (by
    intro l₁ l₂ Y k₁ k₂ g h₁ h₂
    obtain ⟨m, a₁, a₂, j, rfl, rfl⟩ := hover l₁ l₂ Y k₁ k₂ (h₁.trans h₂.symm)
    have h' : ∀ {n : L} (a : n ⟶ m), (E.map a).base.unop ≫ (b n).unop = (b m).unop := fun {n} a => by
      obtain ⟨hb, _⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1 (hc a)
      exact congrArg Quiver.Hom.unop hb
    have e (l : L) (a : l ⟶ m) (g : Y ⟶ U) (hg) :
        pullHom (ψ l) (j ≫ (E.map a).base.unop) g g hg hg =
          pullHom (ψ m) j g g (by rw [← hg, Category.assoc, h' a]) (by rw [← hg, Category.assoc, h' a]) := by
      rw [← key a (h' a), pullHom_pullHom]
    rw [e l₁ a₁, e l₂ a₂])
  refine (existsUnique_congr fun θ => forall_congr' fun l => ?_).1 this
  exact (IsIso.eq_comp_inv (c' l))

/-- Let `F` be a prestack. Two arrows of the Grothendieck category of `F` with the same arrow of
test objects agree if their composites with a covering family of arrows agree. -/
@[blueprint "prestack_grothendieck_hom_ext"]
theorem prestack_grothendieck_hom_ext (J : GrothendieckTopology C) [F.IsPrestack J]
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {p q : F.Grothendieck} (f g : p ⟶ q)
    (hfg : f.base = g.base) {L : Type w} (e : L → F.Grothendieck) (r : ∀ l, q ⟶ e l)
    (hcov : Sieve.ofArrows (fun l => (e l).base.unop) (fun l => (r l).base.unop) ∈ J q.base.unop)
    (h : ∀ l, f ≫ r l = g ≫ r l) : f = g := by
  have iso {V : Cᵒᵖ} {a b : F.obj ⟨V⟩} (f : a ⟶ b) : IsIso f :=
    have := hF V; inferInstance
  obtain ⟨β, φ⟩ := f
  obtain ⟨_, φ'⟩ := g
  dsimp only at hfg
  subst hfg
  congr 1
  apply ((F.fullyFaithfulToDescentData _ hcov).map_bijective
    ((F.map β.toLoc).toFunctor.obj p.fiber) q.fiber).1
  apply Pseudofunctor.DescentData.Hom.ext
  funext l
  change (F.map (r l).base.toLoc).toFunctor.map φ = (F.map (r l).base.toLoc).toFunctor.map φ'
  obtain ⟨_, h₁⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1 (h l)
  replace h₁ : (F.mapComp β.toLoc (r l).base.toLoc).hom.toNatTrans.app p.fiber ≫
      (F.map (r l).base.toLoc).toFunctor.map φ ≫ (r l).fiber =
      (F.mapComp β.toLoc (r l).base.toLoc).hom.toNatTrans.app p.fiber ≫
      (F.map (r l).base.toLoc).toFunctor.map φ' ≫ (r l).fiber :=
    (Category.id_comp _).symm.trans h₁
  rwa [cancel_epi, cancel_mono] at h₁

end HodgeAtoms.Stack
