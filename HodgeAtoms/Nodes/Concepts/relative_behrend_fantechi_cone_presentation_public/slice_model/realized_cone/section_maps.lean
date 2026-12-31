module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_points

/-!
# Maps of the total category of a quotient stack, by their action on sections

A map of objects of `[B/A]` is the same as a natural equivariant map of the sections of the torsors
which respects the maps to `B`. A map `m : y ⟶ y'` of the total category sends sections of the torsor
of `y` over `W` to sections of the torsor of `y'` over the image of `W`. This file has the rules for
this action: identities, composites, restriction, and that it determines the map.
-/

public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- A natural equivariant map of sections over `B` is a map of objects of `[B/A]`. -/
theorem exists_quotientIso_of_sections (y z : QuotientObject J A B d)
    (τ : ∀ W : C, y.torsor.sheaf.obj.obj (op W) → z.torsor.sheaf.obj.obj (op W))
    (hn : ∀ {W W' : C} (f : W ⟶ W') (p : y.torsor.sheaf.obj.obj (op W')),
      τ W (y.torsor.sheaf.obj.map f.op p) = z.torsor.sheaf.obj.map f.op (τ W' p))
    (hs : ∀ (W : C) (a : A.obj.obj (op W)) (p : y.torsor.sheaf.obj.obj (op W)),
      τ W (abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd a) • τ W p)
    (hB : ∀ (W : C) (p : y.torsor.sheaf.obj.obj (op W)), z.toB W (τ W p) = y.toB W p) :
    ∃ f : QuotientIso y z, ∀ (W : C) (p : y.torsor.sheaf.obj.obj (op W)),
      f.toIso.hom.hom.hom.app (op W) p = τ W p := by
  let t : y.torsor ⟶ z.torsor :=
    ⟨⟨{ app := fun W => TypeCat.ofHom (τ W.unop)
        naturality := fun W W' f => ConcreteCategory.hom_ext _ _ fun p => hn f.unop p }⟩,
      fun W g p => by
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A W).surjective g
        exact hs W.unop a.toAdd p⟩
  exact ⟨⟨asIso t, hB⟩, fun W p => rfl⟩

/-- A map of objects of `[B/A]` is determined by its effect on sections. -/
theorem quotientIso_ext_sections {y z : QuotientObject J A B d} {f g : QuotientIso y z}
    (h : ∀ (W : C) (p : y.torsor.sheaf.obj.obj (op W)),
      f.toIso.hom.hom.hom.app (op W) p = g.toIso.hom.hom.hom.app (op W) p) : f = g := by
  refine QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (Sheaf.hom_ext (NatTrans.ext ?_))))
  exact funext fun W => ConcreteCategory.hom_ext _ _ fun p => h W.unop p

/-- The map `m : y ⟶ y'` of the total category sends the section `p` over `W` to the restriction of
the section `p'` over `W'` along `u`. -/
structure SendsSection {y y' : (abelianQuotientStack J A B d).CoGrothendieck} (m : y ⟶ y')
    {W : Over y.base}
    (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W))
    {W' : Over y'.base} (u : (Over.map m.base).obj W ⟶ W')
    (p' : (show sliceQuotientObjects J A B d y'.base from y'.fiber).torsor.sheaf.obj.obj (op W')) :
    Prop where
  /-- The map of torsors sends `p` to the restriction of `p'`. -/
  eq : (QuotientIso.toIso (x := (show sliceQuotientObjects J A B d y.base from y.fiber))
      (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber).hom.hom.hom.app (op W) p =
    (show sliceQuotientObjects J A B d y'.base from y'.fiber).torsor.sheaf.obj.map u.op p'

section

set_option hygiene false in
local notation "obj(" y ")" => (show sliceQuotientObjects J A B d (Pseudofunctor.CoGrothendieck.base y)
  from Pseudofunctor.CoGrothendieck.fiber y)

/-- Every section is sent to a section over the image. -/
theorem SendsSection.exists {y y' : (abelianQuotientStack J A B d).CoGrothendieck} (m : y ⟶ y')
    {W : Over y.base} (p : obj(y).torsor.sheaf.obj.obj (op W)) :
    ∃ q : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W)),
      SendsSection m p (𝟙 _) q := by
  refine ⟨(QuotientIso.toIso (x := obj(y))
      (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber).hom.hom.hom.app (op W) p, ⟨?_⟩⟩
  refine Eq.trans ?_ (congrArg (fun k => obj(y').torsor.sheaf.obj.map k _) op_id.symm)
  exact (ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_id _) _).symm

/-- The restriction to which a section is sent is determined. -/
theorem SendsSection.unique {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' W'' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {q : obj(y').torsor.sheaf.obj.obj (op W')}
    {u' : (Over.map m.base).obj W ⟶ W''} {q' : obj(y').torsor.sheaf.obj.obj (op W'')}
    (h : SendsSection m p u q) (h' : SendsSection m p u' q') :
    obj(y').torsor.sheaf.obj.map u.op q = obj(y').torsor.sheaf.obj.map u'.op q' :=
  h.eq.symm.trans h'.eq

/-- The section over the image to which a section is sent is determined. -/
theorem SendsSection.unique_id {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)}
    {q q' : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W))}
    (h : SendsSection m p (𝟙 _) q) (h' : SendsSection m p (𝟙 _) q') : q = q' := by
  have hid (t : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W))) :
      obj(y').torsor.sheaf.obj.map (𝟙 ((Over.map m.base).obj W)).op t = t := by
    rw [op_id]
    exact ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_id _) t
  exact (hid q).symm.trans ((h.unique h').trans (hid q'))

/-- A map of the total category is injective on sections. -/
theorem SendsSection.injective {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p q : obj(y).torsor.sheaf.obj.obj (op W)} {W' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {p' : obj(y').torsor.sheaf.obj.obj (op W')}
    (h : SendsSection m p u p') (h' : SendsSection m q u p') : p = q :=
  Sheaf.Torsor.injective_app (QuotientIso.toIso (x := obj(y))
    (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber).hom (op W)
      (h.eq.trans h'.eq.symm)

/-- Every section over the image comes from a section. -/
theorem SendsSection.exists_source {y y' : (abelianQuotientStack J A B d).CoGrothendieck}
    (m : y ⟶ y') {W : Over y.base} {W' : Over y'.base} (u : (Over.map m.base).obj W ⟶ W')
    (p' : obj(y').torsor.sheaf.obj.obj (op W')) :
    ∃ p : obj(y).torsor.sheaf.obj.obj (op W), SendsSection m p u p' := by
  let e := QuotientIso.toIso (x := obj(y))
    (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber
  let q : (QuotientObject.pullback J A B d m.base y'.fiber).torsor.sheaf.obj.obj (op W) :=
    obj(y').torsor.sheaf.obj.map u.op p'
  exact ⟨e.inv.hom.hom.app (op W) q,
    ⟨congrArg (fun k => k.hom.hom.app (op W) q) e.inv_hom_id⟩⟩

/-- The structure map to `B` is respected. -/
theorem SendsSection.toB {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {p' : obj(y').torsor.sheaf.obj.obj (op W')}
    (h : SendsSection m p u p') : obj(y).toB W p = B.obj.map u.left.op (obj(y').toB W' p') := by
  refine (QuotientIso.compatible (x := obj(y))
    (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber W p).symm.trans ?_
  refine (congrArg ((QuotientObject.pullback J A B d m.base y'.fiber).toB _) h.eq).trans ?_
  exact (obj(y').toB_natural u p').symm

/-- Sections over the image are acted on by the same elements. -/
theorem SendsSection.smul {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)}
    {q : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W))}
    (h : SendsSection m p (𝟙 _) q) (a : A.obj.obj (op W.left)) :
    SendsSection m (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W)
      (Multiplicative.ofAdd a) • p) (𝟙 _) (abelianSheafToGrpSheafObjEquiv (A.over y'.base)
        (op ((Over.map m.base).obj W)) (Multiplicative.ofAdd a) • q) := by
  have hid (t : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W))) :
      obj(y').torsor.sheaf.obj.map (𝟙 ((Over.map m.base).obj W)).op t = t := by
    rw [op_id]
    exact ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_id _) t
  refine ⟨Eq.trans ?_ (hid _).symm⟩
  refine ((QuotientIso.toIso (x := obj(y)) (y := QuotientObject.pullback J A B d m.base y'.fiber)
    m.fiber).hom.map_smul (op W) _ p).trans ?_
  refine (congrArg _ (h.eq.trans (hid q))).trans ?_
  exact Torsor.pullback_smul J A m.base obj(y').torsor W a q

/-- The section to which a restriction is sent. -/
theorem SendsSection.restrict {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {p' : obj(y').torsor.sheaf.obj.obj (op W')}
    (h : SendsSection m p u p') {V : Over y.base} (f : V ⟶ W) :
    SendsSection m (obj(y).torsor.sheaf.obj.map f.op p) ((Over.map m.base).map f ≫ u) p' := by
  refine ⟨?_⟩
  refine (ConcreteCategory.congr_hom ((QuotientIso.toIso (x := obj(y))
      (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber).hom.hom.hom.naturality f.op)
        p).trans ?_
  refine (congrArg (obj(y').torsor.sheaf.obj.map ((Over.map m.base).map f).op) h.eq).trans ?_
  exact (ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_comp u.op
    ((Over.map m.base).map f).op) p').symm

/-- Restricting the target section moves the restriction into the map. -/
theorem SendsSection.of_restrict {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' W'' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {f : W' ⟶ W''} {p' : obj(y').torsor.sheaf.obj.obj (op W'')} :
    SendsSection m p u (obj(y').torsor.sheaf.obj.map f.op p') ↔ SendsSection m p (u ≫ f) p' := by
  have h : obj(y').torsor.sheaf.obj.map u.op (obj(y').torsor.sheaf.obj.map f.op p') =
      obj(y').torsor.sheaf.obj.map (u ≫ f).op p' :=
    (ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_comp f.op u.op) p').symm
  exact ⟨fun k => ⟨k.eq.trans h⟩, fun k => ⟨k.eq.trans h.symm⟩⟩

/-- The identity sends every section to itself. -/
theorem SendsSection.id (y : (abelianQuotientStack J A B d).CoGrothendieck) {W : Over y.base}
    (p : obj(y).torsor.sheaf.obj.obj (op W))
    (u : (Over.map (𝟙 y : y ⟶ y).base).obj W ⟶ W) (hu : u.left = 𝟙 _) : SendsSection (𝟙 y) p u p := by
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let P : sliceQuotientObjects J A B d y.base := y.fiber
  let k := (QuotientObject.pullbackIdIso J A B d y.base).app P
  have hk (V : (Over y.base)ᵒᵖ) (t) : evaluate k.hom V t =
      P.torsor.sheaf.obj.map ((Over.mapId y.base).inv.app V.unop).op t := rfl
  have hkinv (V : (Over y.base)ᵒᵖ) (t) : evaluate k.inv V (evaluate k.hom V t) = t :=
    congrArg (fun f => evaluate f V t) k.hom_inv_id
  refine ⟨?_⟩
  change evaluate k.inv (op W) p = P.torsor.sheaf.obj.map u.op p
  refine Eq.trans ?_ (hkinv (op W) _)
  refine congrArg (evaluate k.inv (op W)) ((Eq.trans ?_ (hk (op W) _).symm))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p)
  refine (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_id (op W)) p).symm.trans ?_
  refine congrArg (fun m => P.torsor.sheaf.obj.map m p) (Quiver.Hom.unop_inj ?_)
  refine Over.OverMorphism.ext ?_
  exact ((congrArg (_ ≫ ·) hu).trans (Category.comp_id _)).symm

/-- Composites act by composition. -/
theorem SendsSection.comp {y y' y'' : (abelianQuotientStack J A B d).CoGrothendieck}
    {m : y ⟶ y'} {n : y' ⟶ y''} {W : Over y.base} {W' : Over y'.base} {W'' : Over y''.base}
    {p : obj(y).torsor.sheaf.obj.obj (op W)} {p' : obj(y').torsor.sheaf.obj.obj (op W')}
    {p'' : obj(y'').torsor.sheaf.obj.obj (op W'')} {r : (Over.map m.base).obj W ⟶ W'}
    {r' : (Over.map n.base).obj W' ⟶ W''} {t : (Over.map (m ≫ n).base).obj W ⟶ W''}
    (h : SendsSection m p r p') (h' : SendsSection n p' r' p'') (ht : t.left = r.left ≫ r'.left) :
    SendsSection (m ≫ n) p t p'' := by
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let P : sliceQuotientObjects J A B d y''.base := y''.fiber
  let k := (QuotientObject.pullbackCompIso J A B d m.base n.base).app P
  have hk (V : (Over y.base)ᵒᵖ) (t) : evaluate k.hom V t =
      P.torsor.sheaf.obj.map ((Over.mapComp m.base n.base).inv.app V.unop).op t := rfl
  have hkinv (V : (Over y.base)ᵒᵖ) (t) : evaluate k.hom V (evaluate k.inv V t) = t :=
    congrArg (fun f => evaluate f V t) k.inv_hom_id
  have hkinj (V : (Over y.base)ᵒᵖ) (t t') (h : evaluate k.hom V t = evaluate k.hom V t') :
      t = t' := by
    have h' : ∀ s, evaluate k.inv V (evaluate k.hom V s) = s := fun s =>
      congrArg (fun f => evaluate f V s) k.hom_inv_id
    rw [← h' t, h, h' t']
  have h3 : evaluate (y := obj(y')) (z := QuotientObject.pullback J A B d n.base P) n.fiber
        (op ((Over.map m.base).obj W)) (obj(y').torsor.sheaf.obj.map r.op p') =
      P.torsor.sheaf.obj.map ((Over.map n.base).map r).op (P.torsor.sheaf.obj.map r'.op p'') :=
    (ConcreteCategory.congr_hom ((QuotientIso.toIso (x := obj(y'))
      (y := QuotientObject.pullback J A B d n.base P) n.fiber).hom.hom.hom.naturality r.op)
        p').trans (congrArg (P.torsor.sheaf.obj.map ((Over.map n.base).map r).op) h'.eq)
  refine ⟨?_⟩
  change evaluate k.inv (op W) (evaluate (z := QuotientObject.pullback J A B d n.base P) n.fiber
    (op ((Over.map m.base).obj W)) (evaluate (y := obj(y))
      (z := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber (op W) p)) = _
  refine hkinj (op W) _ _ ((hkinv (op W) _).trans ?_)
  refine (congrArg (evaluate (z := QuotientObject.pullback J A B d n.base P) n.fiber _) h.eq).trans ?_
  refine h3.trans (Eq.trans ?_ (hk (op W) _).symm)
  refine (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p'').symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p'')
  refine congrArg (fun m => P.torsor.sheaf.obj.map m p'') (Quiver.Hom.unop_inj ?_)
  refine Over.OverMorphism.ext ?_
  exact ((congrArg (_ ≫ ·) ht).trans (Category.id_comp _)).symm

/-- Two maps of the total category with the same base and the same effect on sections agree. -/
theorem SendsSection.hom_ext {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m n : y ⟶ y'}
    (hb : m.base = n.base)
    (h : ∀ {W : Over y.base} (p : obj(y).torsor.sheaf.obj.obj (op W))
      (q : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W)))
      (u : (Over.map n.base).obj W ⟶ (Over.map m.base).obj W), u.left = 𝟙 _ →
        SendsSection m p (𝟙 _) q → SendsSection n p u q) : m = n := by
  obtain ⟨g, f⟩ := m
  obtain ⟨g', f'⟩ := n
  obtain rfl : g = g' := hb
  refine congrArg (fun t => (⟨g, t⟩ : y ⟶ y')) (quotientIso_ext_sections (y := obj(y))
    (z := QuotientObject.pullback J A B d g y'.fiber) fun W p => ?_)
  obtain ⟨q, hq⟩ := SendsSection.exists (⟨g, f⟩ : y ⟶ y') p
  exact hq.eq.trans (h p q (𝟙 _) rfl hq).eq.symm

/-- A map of bases and a natural equivariant map of sections over it give a map of the total
category. -/
theorem SendsSection.exists_hom {y y' : (abelianQuotientStack J A B d).CoGrothendieck}
    (g : y.base ⟶ y'.base)
    (τ : ∀ W : Over y.base, obj(y).torsor.sheaf.obj.obj (op W) →
      obj(y').torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
    (hn : ∀ {W W' : Over y.base} (f : W ⟶ W') (p : obj(y).torsor.sheaf.obj.obj (op W')),
      τ W (obj(y).torsor.sheaf.obj.map f.op p) =
        obj(y').torsor.sheaf.obj.map ((Over.map g).map f).op (τ W' p))
    (hs : ∀ (W : Over y.base) (a : A.obj.obj (op W.left)) (p : obj(y).torsor.sheaf.obj.obj (op W)),
      τ W (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv (A.over y'.base) (op ((Over.map g).obj W))
          (Multiplicative.ofAdd a) • τ W p)
    (hB : ∀ (W : Over y.base) (p : obj(y).torsor.sheaf.obj.obj (op W)),
      obj(y').toB ((Over.map g).obj W) (τ W p) = obj(y).toB W p) :
    ∃ f : y.fiber ⟶ ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.obj y'.fiber,
      ∀ (W : Over y.base) (p : obj(y).torsor.sheaf.obj.obj (op W)),
        SendsSection (⟨g, f⟩ : y ⟶ y') p (𝟙 ((Over.map g).obj W)) (τ W p) := by
  obtain ⟨f, hf⟩ := exists_quotientIso_of_sections obj(y)
    (QuotientObject.pullback J A B d g y'.fiber) τ hn
    (fun W a p => (hs W a p).trans (Torsor.pullback_smul J A g obj(y').torsor W a (τ W p)).symm) hB
  refine ⟨f, fun W p => ⟨(hf W p).trans ?_⟩⟩
  refine Eq.trans ?_ (congrArg (fun k => obj(y').torsor.sheaf.obj.map k _) op_id.symm)
  exact (ConcreteCategory.congr_hom (obj(y').torsor.sheaf.obj.map_id _) _).symm

end

end HodgeAtoms.Stack
