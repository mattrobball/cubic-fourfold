module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_descend_hom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical.api

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u w w'

namespace HodgeAtoms.Stack

section CoGrothendieck

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

set_option backward.isDefEq.respectTransparency false in
/-- An arrow of fibres compatible with two arrows of the fibred category gives a
commutative square. -/
private theorem coGrothendieck_square {U V : C} {x x' : F.obj ⟨op U⟩} {y y' : F.obj ⟨op V⟩}
    (f : U ⟶ V)
    (φ : x ⟶ (F.map f.op.toLoc).toFunctor.obj y) (φ' : x' ⟶ (F.map f.op.toLoc).toFunctor.obj y')
    (θ : x ⟶ x') (κ : y ⟶ y') (h : θ ≫ φ' = φ ≫ (F.map f.op.toLoc).toFunctor.map κ) :
    (⟨f, φ⟩ : Pseudofunctor.CoGrothendieck.Hom ⟨U, x⟩ ⟨V, y⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι F V).map κ =
      (Pseudofunctor.CoGrothendieck.ι F U).map θ ≫
        (⟨f, φ'⟩ : Pseudofunctor.CoGrothendieck.Hom ⟨U, x'⟩ ⟨V, y'⟩) := by
  have h₁ : (⟨f, φ⟩ : Pseudofunctor.CoGrothendieck.Hom ⟨U, x⟩ ⟨V, y⟩) ≫
      (Pseudofunctor.CoGrothendieck.ι F V).map κ =
      (⟨f, φ ≫ (F.map f.op.toLoc).toFunctor.map κ⟩ :
        Pseudofunctor.CoGrothendieck.Hom ⟨U, x⟩ ⟨V, y'⟩) := by
    obtain ⟨e, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1
      (Category.comp_id (⟨f, 𝟙 _⟩ : (⟨U, (F.map f.op.toLoc).toFunctor.obj y'⟩ :
        F.CoGrothendieck) ⟶ ⟨V, y'⟩))
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id f) ?_
    have h' := congrArg (fun g => φ ≫ (F.map f.op.toLoc).toFunctor.map κ ≫ g) h
    change φ ≫ (F.map f.op.toLoc).toFunctor.map (κ ≫ (F.mapId ⟨op V⟩).inv.toNatTrans.app y') ≫
      (F.mapComp (𝟙 V).op.toLoc f.op.toLoc).inv.toNatTrans.app y' =
        (φ ≫ (F.map f.op.toLoc).toFunctor.map κ) ≫ eqToHom _
    simpa using h'
  have h₂ : (Pseudofunctor.CoGrothendieck.ι F U).map θ ≫
      (⟨f, φ'⟩ : Pseudofunctor.CoGrothendieck.Hom ⟨U, x'⟩ ⟨V, y'⟩) =
      (⟨f, θ ≫ φ'⟩ : Pseudofunctor.CoGrothendieck.Hom ⟨U, x⟩ ⟨V, y'⟩) := by
    obtain ⟨e, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1
      (Category.id_comp (⟨f, φ'⟩ : (⟨U, x'⟩ : F.CoGrothendieck) ⟶ ⟨V, y'⟩))
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp f) ?_
    have h' := congrArg (fun g => θ ≫ g) h
    change (θ ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app x') ≫
      (F.map (𝟙 U).op.toLoc).toFunctor.map φ' ≫
      (F.mapComp f.op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y' = (θ ≫ φ') ≫ eqToHom _
    simpa using h'
  rw [h₁, h₂, h]

end CoGrothendieck

variable {C : Type u} [Category.{v} C] {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

set_option backward.isDefEq.respectTransparency false in
/-- Let `F` be a groupoid-valued prestack and `d, d'` two morphisms `P ⟶ F`. Suppose the values of
`d` and of `d'` at each object of the total category of `P` carry cocones to one diagram, with the
same covering base arrows that are compared in the diagram, and these cocones are compatible with
the arrows of the total category. Then the total functors of `d` and `d'` are isomorphic over the
identity of the base. -/
@[blueprint "prestack_cocone_nat_iso"]
theorem prestack_cocone_exists_natIso (J : GrothendieckTopology C) [F.IsPrestack J]
    [hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)] (d d' : P ⟶ F)
    {L : P.CoGrothendieck → Type w} [∀ t, Category.{w'} (L t)] (E : ∀ t, L t ⥤ F.Grothendieck)
    (α : ∀ (t : P.CoGrothendieck) (l : L t),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : F.Grothendieck) ⟶ (E t).obj l)
    (α' : ∀ (t : P.CoGrothendieck) (l : L t),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber⟩ : F.Grothendieck) ⟶ (E t).obj l)
    (hbase : ∀ t l, (α' t l).base = (α t l).base)
    (hα : ∀ (t : P.CoGrothendieck) {l m : L t} (a : l ⟶ m), α t l ≫ (E t).map a = α t m)
    (hα' : ∀ (t : P.CoGrothendieck) {l m : L t} (a : l ⟶ m), α' t l ≫ (E t).map a = α' t m)
    (hcover : ∀ t : P.CoGrothendieck, Sieve.ofArrows (fun l => ((E t).obj l).base.unop)
      (fun l => (α t l).base.unop) ∈ J t.base)
    (hover : ∀ (t : P.CoGrothendieck) (l₁ l₂ : L t) (Y : C)
      (k₁ : Y ⟶ ((E t).obj l₁).base.unop) (k₂ : Y ⟶ ((E t).obj l₂).base.unop),
      k₁ ≫ (α t l₁).base.unop = k₂ ≫ (α t l₂).base.unop →
      ∃ (m : L t) (a₁ : l₁ ⟶ m) (a₂ : l₂ ⟶ m) (j : Y ⟶ ((E t).obj m).base.unop),
        j ≫ ((E t).map a₁).base.unop = k₁ ∧ j ≫ ((E t).map a₂).base.unop = k₂)
    (f : ∀ {t t' : P.CoGrothendieck}, (t ⟶ t') → L t → L t')
    (r : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t), (E t).obj l ⟶ (E t').obj (f m l))
    (hiso : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t), IsIso (r m l).base)
    (hr : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
      (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : F.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫ α t l ≫ r m l = α t' (f m l))
    (hr' : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
      (⟨((Pseudofunctor.CoGrothendieck.map d').map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d').map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d').obj t').fiber⟩ : F.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber⟩) ≫ α' t l ≫ r m l =
        α' t' (f m l)) :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ t, (Pseudofunctor.CoGrothendieck.forget F).map (e.hom.app t) = 𝟙 t.base := by
  let x (t : P.CoGrothendieck) : F.obj ⟨op t.base⟩ := (d.app ⟨op t.base⟩).toFunctor.obj t.fiber
  let x' (t : P.CoGrothendieck) : F.obj ⟨op t.base⟩ := (d'.app ⟨op t.base⟩).toFunctor.obj t.fiber
  have iso {V : Cᵒᵖ} {a b : F.obj ⟨V⟩} (f : a ⟶ b) : IsIso f :=
    have := hF V; inferInstance
  let α₁ (t : P.CoGrothendieck) (l : L t) :
    (⟨op t.base, x t⟩ : F.Grothendieck) ⟶ (E t).obj l := α t l
  let α₂ (t : P.CoGrothendieck) (l : L t) :
    (⟨op t.base, x' t⟩ : F.Grothendieck) ⟶ (E t).obj l := α' t l
  let β (t : P.CoGrothendieck) (l : L t) :
      (F.map (α₁ t l).base.toLoc).toFunctor.obj (x' t) ⟶ ((E t).obj l).fiber :=
    eqToHom (congrArg (fun b : op t.base ⟶ ((E t).obj l).base =>
      (F.map b.toLoc).toFunctor.obj (x' t)) (hbase t l).symm) ≫ (α₂ t l).fiber
  have hβ (t) (l) : (⟨(α₁ t l).base, β t l⟩ : Pseudofunctor.Grothendieck.Hom
      (⟨op t.base, x' t⟩ : F.Grothendieck) ((E t).obj l)) = α₂ t l :=
    Pseudofunctor.Grothendieck.Hom.ext _ _ (hbase t l).symm (by simp [β])
  have hex (t) := prestack_cocone_existsUnique_hom J hF
    (x t) (x' t) (E t) (fun l => (α₁ t l).base) (fun l => (α₁ t l).fiber) (β t)
    (fun a => hα t a) (fun {l m} a => by
      rw [hβ, hβ]
      exact hα' t a) (hcover t) (hover t)
  choose θ hθ _ using hex
  have vθ (t) (l) : grothendieckVertical (θ t) ≫ α₂ t l = α₁ t l := by
    rw [← hβ, grothendieckVertical_comp]
    exact congrArg (Pseudofunctor.Grothendieck.Hom.mk (α₁ t l).base) (hθ t l)
  have hnat {t t' : P.CoGrothendieck} (m : t ⟶ t') :
      θ t ≫ ((Pseudofunctor.CoGrothendieck.map d').map m).fiber =
        ((Pseudofunctor.CoGrothendieck.map d).map m).fiber ≫
          (F.map m.base.op.toLoc).toFunctor.map (θ t') := by
    let φ : x t ⟶ (F.map m.base.op.toLoc).toFunctor.obj (x t') :=
      ((Pseudofunctor.CoGrothendieck.map d).map m).fiber
    let φ' : x' t ⟶ (F.map m.base.op.toLoc).toFunctor.obj (x' t') :=
      ((Pseudofunctor.CoGrothendieck.map d').map m).fiber
    let s : (⟨op t'.base, x t'⟩ : F.Grothendieck) ⟶ ⟨op t.base, x t⟩ := ⟨m.base.op, inv φ⟩
    let s' : (⟨op t'.base, x' t'⟩ : F.Grothendieck) ⟶ ⟨op t.base, x' t⟩ := ⟨m.base.op, inv φ'⟩
    have hs (l) : s ≫ α₁ t l ≫ r m l = α₁ t' (f m l) := hr m l
    have hs' (l) : s' ≫ α₂ t l ≫ r m l = α₂ t' (f m l) := hr' m l
    have hcov : Sieve.ofArrows (fun l => ((E t').obj (f m l)).base.unop)
        (fun l => (α₂ t l ≫ r m l).base.unop) ∈ J t.base := by
      refine J.superset_covering ?_ (hcover t)
      rintro V _ ⟨V', k, _, ⟨l⟩, rfl⟩
      have := hiso m l
      refine ⟨_, k ≫ (inv (r m l).base).unop, _, ⟨l⟩, ?_⟩
      have e₁ : (α₂ t l ≫ r m l).base.unop = (r m l).base.unop ≫ (α₁ t l).base.unop :=
        congrArg (fun g => (r m l).base.unop ≫ Quiver.Hom.unop g) (hbase t l)
      have e₂ : (inv (r m l).base).unop ≫ (r m l).base.unop = 𝟙 _ :=
        congrArg Quiver.Hom.unop (IsIso.hom_inv_id (r m l).base)
      rw [e₁, Category.assoc, reassoc_of% e₂]
    have key : grothendieckVertical (θ t') ≫ s' = s ≫ grothendieckVertical (θ t) := by
      refine prestack_grothendieck_hom_ext J hF _ _
        (((congrArg (· ≫ m.base.op) (grothendieckVertical_base (θ t'))).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (congrArg (m.base.op ≫ ·) (grothendieckVertical_base (θ t)).symm)) _
        (fun l => α₂ t l ≫ r m l) hcov fun l => ?_
      rw [Category.assoc, hs', vθ, Category.assoc, reassoc_of% (vθ t l), hs]
    rw [grothendieckVertical_comp, comp_grothendieckVertical] at key
    obtain ⟨_, h⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1 key
    replace h : (F.map m.base.op.toLoc).toFunctor.map (θ t') ≫ inv φ' = inv φ ≫ θ t :=
      (Category.id_comp _).symm.trans h
    change θ t ≫ φ' = φ ≫ (F.map m.base.op.toLoc).toFunctor.map (θ t')
    rw [IsIso.comp_inv_eq] at h
    rw [h, Category.assoc, IsIso.hom_inv_id_assoc]
  exact ⟨NatIso.ofComponents (fun t =>
    (Pseudofunctor.CoGrothendieck.ι F t.base).mapIso (asIso (θ t))) (fun {t t'} m =>
      coGrothendieck_square m.base _ _ (θ t) (θ t') (hnat m)), fun t => rfl⟩

end HodgeAtoms.Stack
