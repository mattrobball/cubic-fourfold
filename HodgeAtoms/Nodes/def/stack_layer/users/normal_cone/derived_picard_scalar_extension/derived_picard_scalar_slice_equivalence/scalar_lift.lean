module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_cells
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_laws

public section

set_option linter.style.haveILetI false

universe u v w u' v'

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

open scoped MonoidalCategory

/-- Composition comparisons of a category-valued pseudofunctor on a locally discrete base,
associated to the right. -/
private theorem scalarMapComp_hom_assoc {B₀ : Type*} [Category B₀]
    (F : Pseudofunctor (LocallyDiscrete B₀) Cat.{v', u'}) {a b c d : B₀}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (z : F.obj ⟨a⟩) :
    (F.mapComp (f ≫ g).toLoc h.toLoc).hom.toNatTrans.app z ≫
        (F.map h.toLoc).toFunctor.map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app z) =
      eqToHom (congrArg (fun k : a ⟶ d => (F.map k.toLoc).toFunctor.obj z)
          (Category.assoc f g h)) ≫
        (F.mapComp f.toLoc (g ≫ h).toLoc).hom.toNatTrans.app z ≫
        (F.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((F.map f.toLoc).toFunctor.obj z) := by
  have e := F.map₂_associator_app f.toLoc g.toLoc h.toLoc z
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at e
  have e' := congrArg (fun k => k ≫
    (F.mapComp f.toLoc (g.toLoc ≫ h.toLoc)).hom.toNatTrans.app z ≫
    (F.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((F.map f.toLoc).toFunctor.obj z)) e
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app] at e'
  erw [Category.comp_id] at e'
  exact e'.symm

private theorem scalarMapComp_inv_assoc {B₀ : Type*} [Category B₀]
    (F : Pseudofunctor (LocallyDiscrete B₀) Cat.{v', u'}) {a b c d : B₀}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (z : F.obj ⟨a⟩) :
    (F.map h.toLoc).toFunctor.map ((F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app z) ≫
        (F.mapComp (f ≫ g).toLoc h.toLoc).inv.toNatTrans.app z =
      (F.mapComp g.toLoc h.toLoc).inv.toNatTrans.app ((F.map f.toLoc).toFunctor.obj z) ≫
        (F.mapComp f.toLoc (g ≫ h).toLoc).inv.toNatTrans.app z ≫
        eqToHom (congrArg (fun k : a ⟶ d => (F.map k.toLoc).toFunctor.obj z)
          (Category.assoc f g h).symm) := by
  have e := scalarMapComp_hom_assoc F f g h z
  have h₁ : (Cat.Hom.toNatIso (F.mapComp (f ≫ g).toLoc h.toLoc)).app z ≪≫
        (F.map h.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app z) =
      eqToIso (congrArg (fun k : a ⟶ d => (F.map k.toLoc).toFunctor.obj z)
          (Category.assoc f g h)) ≪≫
        (Cat.Hom.toNatIso (F.mapComp f.toLoc (g ≫ h).toLoc)).app z ≪≫
        (Cat.Hom.toNatIso (F.mapComp g.toLoc h.toLoc)).app
          ((F.map f.toLoc).toFunctor.obj z) :=
    Iso.ext e
  refine (congrArg Iso.inv h₁).trans ?_
  exact Category.assoc _ _ _

private theorem scalarAssocDiagram {E : Type*} [Category* E]
    {x0 x1 x2 x3 x4 x5 x6 x7 y1 z0 z1 w1 w2 w3 : E}
    {k1 : x0 ⟶ x1} {lA : x1 ⟶ x2} {a : x2 ⟶ x3} {b : x3 ⟶ x4} {c : x4 ⟶ x5} {d : x5 ⟶ x6}
    {e : x6 ⟶ x7} {k4 : x1 ⟶ y1} {lC : y1 ⟶ x3} {q : x0 ⟶ z0} {k2 : z0 ⟶ z1} {k3 : z1 ⟶ y1}
    {f' : x4 ⟶ w1} {g : w1 ⟶ w2} {f'' : x5 ⟶ w2} {h : w2 ⟶ w3} {q' : w3 ⟶ x7}
    (hn : k4 ≫ lC = lA ≫ a) (hP : k1 ≫ k4 = q ≫ k2 ≫ k3) (hQ : d ≫ e = f'' ≫ h ≫ q')
    (hq : c ≫ f'' = f' ≫ g) :
    k1 ≫ lA ≫ (a ≫ b ≫ c ≫ d) ≫ e =
      q ≫ (k2 ≫ (k3 ≫ lC ≫ b ≫ f') ≫ g ≫ h) ≫ q' := by
  simp only [Category.assoc]
  rw [hQ, ← reassoc_of% hn, reassoc_of% hP, reassoc_of% hq]

private theorem scalarUnitDiagram {E : Type*} [Category* E]
    {x0 x1 x2 x3 x4 y y' : E} {k1 : x0 ⟶ x1} {k2 : x1 ⟶ x2} {u : x2 ⟶ x3} {v : x3 ⟶ x4}
    {w : x4 ⟶ y'} {q : x0 ⟶ x2} {n : x2 ⟶ y} {u' : y ⟶ x4}
    (hP : k1 ≫ k2 = q) (hq : n ≫ u' = u ≫ v) {q' : y ⟶ y'} (hQ : u' ≫ w = q') :
    k1 ≫ (k2 ≫ u) ≫ v ≫ w = q ≫ n ≫ q' := by
  simp only [Category.assoc]
  rw [← reassoc_of% hq, hQ, reassoc_of% hP]

private theorem scalarUnitDiagram_left {E : Type*} [Category* E]
    {x0 x1 x2 a1 a2 y3 y4 : E} {k1 : x0 ⟶ x1} {k2 : x1 ⟶ x2} {q : x0 ⟶ x2}
    {n₁ : x1 ⟶ a1} {n₂ : x2 ⟶ a2} {A : a1 ⟶ a2} {N : a1 ⟶ y3}
    (i : y4 ≅ y3) (j : y3 ≅ a2) (p : y4 = a2)
    (hP : k1 ≫ k2 = q) (hn : k2 ≫ n₂ = n₁ ≫ A) (hQ : eqToHom p = i.hom ≫ j.hom)
    (hN : N = A ≫ j.inv) :
    k1 ≫ n₁ ≫ N ≫ i.inv = q ≫ n₂ ≫ eqToHom p.symm := by
  subst hP hN p
  have h : j.inv ≫ i.inv = 𝟙 _ := by
    rw [← cancel_epi j.hom, ← cancel_epi i.hom]
    simpa using hQ
  simp only [Category.assoc, h, eqToHom_refl, Category.comp_id]
  rw [hn]

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection R).toFunctor
set_option quotPrecheck false in
local notation "scal[" b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids R) b).map
      (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s))

section Cells

variable (P Q : Pseudofunctor (LocallyDiscrete (Grothendieck (scalarMonoids R))) Cat.{v', u'})
  (app : ∀ b : Cᵒᵖ, P.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩ ⥤ Q.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)

/-- A morphism of the scalar Grothendieck category together with a naturality cell for the
given fibre functors. -/
private abbrev ScalarCell (b c : Cᵒᵖ) :=
  Σ f : (pur).obj b ⟶ (pur).obj c,
    ((P.map f.toLoc).toFunctor ⋙ app c ⟶ app b ⋙ (Q.map f.toLoc).toFunctor)

/-- Pasting of naturality cells, written with whiskerings. -/
private def scalarPasteWhisker {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) :
    (P.map (x.1 ≫ y.1).toLoc).toFunctor ⋙ app d ⟶ app b ⋙ (Q.map (x.1 ≫ y.1).toLoc).toFunctor :=
  Functor.whiskerRight (P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans (app d) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (P.map x.1.toLoc).toFunctor y.2 ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight x.2 (Q.map y.1.toLoc).toFunctor ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (app b) (Cat.Hom.toNatIso (Q.mapComp x.1.toLoc y.1.toLoc)).inv

private theorem scalarPasteWhisker_app {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) (z : P.obj ⟨(pur).obj b⟩) :
    (scalarPasteWhisker R P Q app x y).app z =
      (app d).map ((P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans.app z) ≫
        y.2.app ((P.map x.1.toLoc).toFunctor.obj z) ≫
        (Q.map y.1.toLoc).toFunctor.map (x.2.app z) ≫
        (Q.mapComp x.1.toLoc y.1.toLoc).inv.toNatTrans.app ((app b).obj z) := by
  change (app d).map ((P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
      y.2.app ((P.map x.1.toLoc).toFunctor.obj z) ≫ 𝟙 _ ≫
      (Q.map y.1.toLoc).toFunctor.map (x.2.app z) ≫ 𝟙 _ ≫
      (Q.mapComp x.1.toLoc y.1.toLoc).inv.toNatTrans.app ((app b).obj z) = _
  erw [Category.id_comp, Category.id_comp, Category.id_comp]

/-- Pasting of naturality cells. -/
private def scalarPaste {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) : ScalarCell R P Q app b d :=
  ⟨x.1 ≫ y.1,
    { app := fun z =>
        (app d).map ((P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans.app z) ≫
          y.2.app ((P.map x.1.toLoc).toFunctor.obj z) ≫
          (Q.map y.1.toLoc).toFunctor.map (x.2.app z) ≫
          (Q.mapComp x.1.toLoc y.1.toLoc).inv.toNatTrans.app ((app b).obj z)
      naturality := fun z z' φ => by
        have h := (scalarPasteWhisker R P Q app x y).naturality φ
        rw [scalarPasteWhisker_app, scalarPasteWhisker_app] at h
        exact h }⟩

private theorem scalarPaste_app {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) (z : P.obj ⟨(pur).obj b⟩) :
    (scalarPaste R P Q app x y).2.app z =
      (app d).map ((P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans.app z) ≫
        y.2.app ((P.map x.1.toLoc).toFunctor.obj z) ≫
        (Q.map y.1.toLoc).toFunctor.map (x.2.app z) ≫
        (Q.mapComp x.1.toLoc y.1.toLoc).inv.toNatTrans.app ((app b).obj z) := by
  rfl

private theorem scalarPaste_eq_whisker {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) :
    (scalarPaste R P Q app x y).2 = scalarPasteWhisker R P Q app x y :=
  NatTrans.ext (funext fun z => (scalarPasteWhisker_app R P Q app x y z).symm)

/-- The identity naturality cell, written with whiskerings. -/
private def scalarCellIdWhisker (b : Cᵒᵖ) :
    (P.map (𝟙 ((pur).obj b)).toLoc).toFunctor ⋙ app b ⟶
      app b ⋙ (Q.map (𝟙 ((pur).obj b)).toLoc).toFunctor :=
  Functor.whiskerRight (P.mapId ⟨(pur).obj b⟩).hom.toNatTrans (app b) ≫
    (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (app b) (Cat.Hom.toNatIso (Q.mapId ⟨(pur).obj b⟩)).inv

private theorem scalarCellIdWhisker_app (b : Cᵒᵖ) (z : P.obj ⟨(pur).obj b⟩) :
    (scalarCellIdWhisker R P Q app b).app z =
      (app b).map ((P.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app z) ≫
        (Q.mapId ⟨(pur).obj b⟩).inv.toNatTrans.app ((app b).obj z) := by
  change (app b).map ((P.mapId ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩).hom.toNatTrans.app z) ≫
      𝟙 _ ≫ 𝟙 _ ≫
      (Q.mapId ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩).inv.toNatTrans.app
        ((app b).obj z) = _
  erw [Category.id_comp, Category.id_comp]

/-- The identity naturality cell. -/
private def scalarCellId (b : Cᵒᵖ) : ScalarCell R P Q app b b :=
  ⟨𝟙 _,
    { app := fun z =>
        (app b).map ((P.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app z) ≫
          (Q.mapId ⟨(pur).obj b⟩).inv.toNatTrans.app ((app b).obj z)
      naturality := fun z z' φ => by
        have h := (scalarCellIdWhisker R P Q app b).naturality φ
        rw [scalarCellIdWhisker_app, scalarCellIdWhisker_app] at h
        exact h }⟩

private theorem scalarCell_ext {b c : Cᵒᵖ} {x y : ScalarCell R P Q app b c} (h : x.1 = y.1)
    (happ : ∀ z, x.2.app z =
      (app c).map (eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
        (P.map k.toLoc).toFunctor.obj z) h)) ≫ y.2.app z ≫
      eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
        (Q.map k.toLoc).toFunctor.obj ((app b).obj z)) h.symm)) :
    x = y := by
  obtain ⟨f, n⟩ := x
  obtain ⟨g, m⟩ := y
  dsimp only at h
  subst h
  have : n = m := by
    ext z
    refine (happ z).trans ?_
    change (app c).map (𝟙 _) ≫ m.app z ≫ 𝟙 _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [this]

private theorem scalarPaste_assoc {b c d e : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) (z : ScalarCell R P Q app d e) :
    scalarPaste R P Q app (scalarPaste R P Q app x y) z =
      scalarPaste R P Q app x (scalarPaste R P Q app y z) := by
  refine scalarCell_ext R P Q app (Category.assoc x.1 y.1 z.1) fun t => ?_
  obtain ⟨f, n⟩ := x
  obtain ⟨g, m⟩ := y
  obtain ⟨h, l⟩ := z
  have hn := l.naturality ((P.mapComp f.toLoc g.toLoc).hom.toNatTrans.app t)
  have hq := (Cat.Hom.toNatIso (Q.mapComp g.toLoc h.toLoc)).inv.naturality (n.app t)
  have hP := congrArg (app e).map (scalarMapComp_hom_assoc P f g h t)
  have hQ := scalarMapComp_inv_assoc Q f g h ((app b).obj t)
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hP
  dsimp only [scalarPaste]
  simp only [Functor.map_comp]
  erw [Functor.map_comp]
  exact scalarAssocDiagram hn hP hQ hq

private theorem scalarPaste_id {b c : Cᵒᵖ} (x : ScalarCell R P Q app b c) :
    scalarPaste R P Q app x (scalarCellId R P Q app c) = x := by
  refine scalarCell_ext R P Q app (Category.comp_id x.1) fun t => ?_
  obtain ⟨f, n⟩ := x
  have hP := P.map₂_right_unitor_app f.toLoc t
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at hP
  have hQ := Q.map₂_right_unitor_app f.toLoc ((app b).obj t)
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at hQ
  have hQ' : (Q.mapId ⟨(pur).obj c⟩).inv.toNatTrans.app
        ((Q.map f.toLoc).toFunctor.obj ((app b).obj t)) ≫
      (Q.mapComp f.toLoc (𝟙 ((pur).obj c)).toLoc).inv.toNatTrans.app ((app b).obj t) =
      eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
        (Q.map k.toLoc).toFunctor.obj ((app b).obj t)) (Category.comp_id f).symm) := by
    have h₁ : (Cat.Hom.toNatIso (Q.mapComp f.toLoc (𝟙 ((pur).obj c)).toLoc)).app ((app b).obj t) ≪≫
          (Cat.Hom.toNatIso (Q.mapId ⟨(pur).obj c⟩)).app
            ((Q.map f.toLoc).toFunctor.obj ((app b).obj t)) =
        eqToIso (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
          (Q.map k.toLoc).toFunctor.obj ((app b).obj t)) (Category.comp_id f)) :=
      Iso.ext hQ.symm
    exact congrArg Iso.inv h₁
  have hq := (Cat.Hom.toNatIso (Q.mapId ⟨(pur).obj c⟩)).inv.naturality (n.app t)
  dsimp only [Cat.Hom.id_toFunctor, Functor.id_obj, Functor.id_map, Cat.Hom.toNatIso] at hq
  have hP' := congrArg (app c).map hP
  erw [Functor.map_comp] at hP'
  dsimp only [scalarPaste, scalarCellId]
  exact scalarUnitDiagram hP'.symm hq hQ'

private theorem scalarId_paste {b c : Cᵒᵖ} (x : ScalarCell R P Q app b c) :
    scalarPaste R P Q app (scalarCellId R P Q app b) x = x := by
  refine scalarCell_ext R P Q app (Category.id_comp x.1) fun t => ?_
  obtain ⟨f, n⟩ := x
  have hP := P.map₂_left_unitor_app f.toLoc t
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at hP
  have hQ := Q.map₂_left_unitor_app f.toLoc ((app b).obj t)
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at hQ
  have hn := n.naturality ((P.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app t)
  exact scalarUnitDiagram_left
    ((Cat.Hom.toNatIso (Q.mapComp (𝟙 ((pur).obj b)).toLoc f.toLoc)).app ((app b).obj t))
    ((Q.map f.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Q.mapId ⟨(pur).obj b⟩)).app ((app b).obj t)))
    (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
        (Q.map k.toLoc).toFunctor.obj ((app b).obj t)) (Category.id_comp f))
    ((Functor.map_comp _ _ _).symm.trans (congrArg (app c).map hP.symm)) hn hQ
    (Functor.map_comp _ _ _)

private theorem scalarPaste_isIso {b c d : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (y : ScalarCell R P Q app c d) [IsIso x.2] [IsIso y.2] :
    IsIso (scalarPaste R P Q app x y).2 := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun z => ?_)
  rw [scalarPaste_app]
  haveI h₁ : IsIso ((P.mapComp x.1.toLoc y.1.toLoc).hom.toNatTrans.app z) :=
    ((Cat.Hom.toNatIso (P.mapComp x.1.toLoc y.1.toLoc)).app z).isIso_hom
  haveI h₂ : IsIso ((Q.mapComp x.1.toLoc y.1.toLoc).inv.toNatTrans.app ((app b).obj z)) :=
    ((Cat.Hom.toNatIso (Q.mapComp x.1.toLoc y.1.toLoc)).app ((app b).obj z)).isIso_inv
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_))
  · exact Functor.map_isIso _ _
  · exact NatIso.isIso_app_of_isIso _ _
  · exact Functor.map_isIso _ _
  · exact h₂

/-- The naturality cell of the given morphism, seen as a cell with that morphism. -/
private def scalarCellOfEq {b c : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (f : (pur).obj b ⟶ (pur).obj c) (h : x.1 = f) :
    (P.map f.toLoc).toFunctor ⋙ app c ⟶ app b ⋙ (Q.map f.toLoc).toFunctor := by
  subst h
  exact x.2

private theorem scalarCellOfEq_mk {b c : Cᵒᵖ} (x : ScalarCell R P Q app b c)
    (f : (pur).obj b ⟶ (pur).obj c) (h : x.1 = f) :
    (⟨f, scalarCellOfEq R P Q app x f h⟩ : ScalarCell R P Q app b c) = x := by
  subst h
  rfl

variable (G : ∀ {b c : Cᵒᵖ} (g : b ⟶ c),
    (P.map ((multiplicativeScalarRestrictionSection R).toFunctor.map g).toLoc).toFunctor ⋙ app c ⟶
      app b ⋙ (Q.map ((multiplicativeScalarRestrictionSection R).toFunctor.map g).toLoc).toFunctor)
  (S : ∀ (b : Cᵒᵖ) (s : R.obj b),
    (P.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor ⋙
        app b ⟶
      app b ⋙ (Q.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor)

/-- The cell of a pure restriction. -/
private abbrev scalarPureCell {b c : Cᵒᵖ} (g : b ⟶ c) : ScalarCell R P Q app b c :=
  ⟨(pur).map g, G g⟩

/-- The cell of a scalar. -/
private abbrev scalarActCell (b : Cᵒᵖ) (s : R.obj b) : ScalarCell R P Q app b b :=
  ⟨scal[b, s], S b s⟩

/-- The cell of an arbitrary morphism: restrict, then act by its scalar. -/
private def scalarLiftCell {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    (P.map f.toLoc).toFunctor ⋙ app c ⟶ app b ⋙ (Q.map f.toLoc).toFunctor :=
  scalarCellOfEq R P Q app
    (scalarPaste R P Q app (scalarPureCell R P Q app G f.base)
      (scalarActCell R P Q app S c f.fiber)) f (scalarHom_factor R f)

private theorem scalarLiftCell_eq {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    (⟨f, scalarLiftCell R P Q app G S f⟩ : ScalarCell R P Q app b c) =
      scalarPaste R P Q app (scalarPureCell R P Q app G f.base)
        (scalarActCell R P Q app S c f.fiber) :=
  scalarCellOfEq_mk R P Q app _ _ _

private theorem scalarLiftCell_factor {b c : Cᵒᵖ} (g : b ⟶ c) (s : R.obj c)
    (f : (pur).obj b ⟶ (pur).obj c) (h : f = (pur).map g ≫ scal[c, s]) :
    (⟨f, scalarLiftCell R P Q app G S f⟩ : ScalarCell R P Q app b c) =
      scalarPaste R P Q app (scalarPureCell R P Q app G g)
        (scalarActCell R P Q app S c s) := by
  have hb : f.base = g := by
    subst h
    exact Category.comp_id (X := b) (Y := c) g
  have hf : (show R.obj c from f.fiber) = s := by
    subst h
    erw [scalarAction_fiber_comp, scalarHom_scal_fiber]
    change s * R.map (𝟙 c) (1 : R.obj c) = s
    rw [map_one, mul_one]
  rw [scalarLiftCell_eq]
  exact congrArg₂ (fun (g' : b ⟶ c) (u : R.obj c) =>
    scalarPaste R P Q app (scalarPureCell R P Q app G g') (scalarActCell R P Q app S c u)) hb hf

private theorem scalarLiftCell_pure
    (hS1 : ∀ b : Cᵒᵖ, scalarActCell R P Q app S b 1 = scalarCellId R P Q app b)
    {b c : Cᵒᵖ} (g : b ⟶ c) :
    (⟨(pur).map g, scalarLiftCell R P Q app G S ((pur).map g)⟩ : ScalarCell R P Q app b c) =
      scalarPureCell R P Q app G g := by
  rw [scalarLiftCell_factor R P Q app G S g 1 ((pur).map g)
    (by rw [scalarHom_one]; exact (Category.comp_id _).symm), hS1, scalarPaste_id]

private theorem scalarLiftCell_id
    (hG1 : ∀ b : Cᵒᵖ, scalarPureCell R P Q app G (𝟙 b) = scalarCellId R P Q app b)
    (hS1 : ∀ b : Cᵒᵖ, scalarActCell R P Q app S b 1 = scalarCellId R P Q app b)
    (b : Cᵒᵖ) :
    (⟨𝟙 _, scalarLiftCell R P Q app G S (𝟙 ((pur).obj b))⟩ : ScalarCell R P Q app b b) =
      scalarCellId R P Q app b := by
  have h : 𝟙 ((pur).obj b) = (pur).map (𝟙 b) ≫ scal[b, (1 : R.obj b)] := by
    rw [scalarHom_one, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [scalarLiftCell_factor R P Q app G S (𝟙 b) 1 (𝟙 _) h, hS1, scalarPaste_id, hG1]

private theorem scalarLiftCell_comp
    (hG2 : ∀ (a b c : Cᵒᵖ) (g : a ⟶ b) (g' : b ⟶ c),
      scalarPureCell R P Q app G (g ≫ g') =
        scalarPaste R P Q app (scalarPureCell R P Q app G g) (scalarPureCell R P Q app G g'))
    (hS2 : ∀ (b : Cᵒᵖ) (s t : R.obj b), scalarActCell R P Q app S b (s * t) =
      scalarPaste R P Q app (scalarActCell R P Q app S b t) (scalarActCell R P Q app S b s))
    (hSG : ∀ (b c : Cᵒᵖ) (g : b ⟶ c) (s : R.obj b),
      scalarPaste R P Q app (scalarActCell R P Q app S b s) (scalarPureCell R P Q app G g) =
        scalarPaste R P Q app (scalarPureCell R P Q app G g)
          (scalarActCell R P Q app S c (R.map g s)))
    {b c d : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c)
    (f' : (pur).obj c ⟶ (pur).obj d) :
    (⟨f ≫ f', scalarLiftCell R P Q app G S (f ≫ f')⟩ : ScalarCell R P Q app b d) =
      scalarPaste R P Q app ⟨f, scalarLiftCell R P Q app G S f⟩
        ⟨f', scalarLiftCell R P Q app G S f'⟩ := by
  have key : scalarPaste R P Q app
        (⟨f, scalarLiftCell R P Q app G S f⟩ : ScalarCell R P Q app b c)
        ⟨f', scalarLiftCell R P Q app G S f'⟩ =
      scalarPaste R P Q app (scalarPureCell R P Q app G (f.base ≫ f'.base))
        (scalarActCell R P Q app S d
          ((show R.obj d from f'.fiber) * R.map f'.base (show R.obj c from f.fiber))) := by
    rw [scalarLiftCell_eq, scalarLiftCell_eq, hG2 _ _ _ f.base f'.base, hS2]
    simp only [scalarPaste_assoc]
    exact congrArg (scalarPaste R P Q app _) ((scalarPaste_assoc R P Q app _ _ _).symm.trans
      ((congrArg (fun t => scalarPaste R P Q app t _)
        (hSG _ _ f'.base (show R.obj c from f.fiber))).trans (scalarPaste_assoc R P Q app _ _ _)))
  exact (scalarLiftCell_factor R P Q app G S _ _ _ (congrArg Sigma.fst key)).trans key.symm

end Cells

open Functor in
/-- Pasting two monoidal naturality cells with monoidal composition comparisons gives a
monoidal natural transformation. -/
private theorem isMonoidal_pasteCell {X Y Z X' Y' Z' : Type*} [Category X] [MonoidalCategory X]
    [Category Y] [MonoidalCategory Y] [Category Z] [MonoidalCategory Z] [Category X']
    [MonoidalCategory X'] [Category Y'] [MonoidalCategory Y'] [Category Z'] [MonoidalCategory Z']
    (F₁ : X ⥤ Y) (F₂ : Y ⥤ Z) (F : X ⥤ Z) (G₁ : X' ⥤ Y') (G₂ : Y' ⥤ Z') (G : X' ⥤ Z')
    (a : X ⥤ X') (b : Y ⥤ Y') (c : Z ⥤ Z')
    [F₁.LaxMonoidal] [F₂.LaxMonoidal] [F.LaxMonoidal] [G₁.LaxMonoidal] [G₂.LaxMonoidal]
    [G.LaxMonoidal] [a.LaxMonoidal] [b.LaxMonoidal] [c.LaxMonoidal]
    (μ : F ⟶ F₁ ⋙ F₂) (m : F₂ ⋙ c ⟶ b ⋙ G₂) (n : F₁ ⋙ b ⟶ a ⋙ G₁) (ν : G₁ ⋙ G₂ ⟶ G)
    (hμ : NatTrans.IsMonoidal μ) (hm : NatTrans.IsMonoidal m) (hn : NatTrans.IsMonoidal n)
    (hν : NatTrans.IsMonoidal ν) :
    NatTrans.IsMonoidal
      (whiskerRight μ c ≫ (Functor.associator F₁ F₂ c).hom ≫ whiskerLeft F₁ m ≫
        (Functor.associator F₁ b G₂).inv ≫ whiskerRight n G₂ ≫
        (Functor.associator a G₁ G₂).hom ≫ whiskerLeft a ν) := by
  infer_instance

section Monoidal

variable (P Q : PicardStackDiagram (Grothendieck (scalarMonoids R)))
  (hP : P.Transition) (hQ : Q.Transition)
  (app : ∀ b : Cᵒᵖ, P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩ ⥤ Q.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩)
  (br : ∀ b : Cᵒᵖ,
    letI := P.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := Q.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := P.symmetric ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := Q.symmetric ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    (app b).Braided)

/-- The naturality cell is a monoidal natural transformation. -/
private def ScalarCellMonoidal {b c : Cᵒᵖ} (x : ScalarCell R P.diagram Q.diagram app b c) :
    Prop :=
  letI := P.monoidal ⟨(pur).obj b⟩
  letI := Q.monoidal ⟨(pur).obj b⟩
  letI := P.symmetric ⟨(pur).obj b⟩
  letI := Q.symmetric ⟨(pur).obj b⟩
  letI := P.monoidal ⟨(pur).obj c⟩
  letI := Q.monoidal ⟨(pur).obj c⟩
  letI := P.symmetric ⟨(pur).obj c⟩
  letI := Q.symmetric ⟨(pur).obj c⟩
  letI := br b
  letI := br c
  letI := hP x.1.toLoc
  letI := hQ x.1.toLoc
  NatTrans.IsMonoidal x.2

private theorem scalarPaste_monoidal (hPc : P.MonoidalCoherences hP)
    (hQc : Q.MonoidalCoherences hQ) {b c d : Cᵒᵖ}
    (x : ScalarCell R P.diagram Q.diagram app b c)
    (y : ScalarCell R P.diagram Q.diagram app c d)
    (hx : ScalarCellMonoidal R P Q hP hQ app br x)
    (hy : ScalarCellMonoidal R P Q hP hQ app br y) :
    ScalarCellMonoidal R P Q hP hQ app br (scalarPaste R P.diagram Q.diagram app x y) := by
  obtain ⟨f, n⟩ := x
  obtain ⟨g, m⟩ := y
  unfold ScalarCellMonoidal at hx hy ⊢
  rw [show (scalarPaste R P.diagram Q.diagram app ⟨f, n⟩ ⟨g, m⟩).2 = _ from
    scalarPaste_eq_whisker R P.diagram Q.diagram app ⟨f, n⟩ ⟨g, m⟩]
  unfold scalarPasteWhisker
  dsimp only [scalarPaste]
  letI := P.monoidal ⟨(pur).obj b⟩
  letI := Q.monoidal ⟨(pur).obj b⟩
  letI := P.symmetric ⟨(pur).obj b⟩
  letI := Q.symmetric ⟨(pur).obj b⟩
  letI := P.monoidal ⟨(pur).obj c⟩
  letI := Q.monoidal ⟨(pur).obj c⟩
  letI := P.symmetric ⟨(pur).obj c⟩
  letI := Q.symmetric ⟨(pur).obj c⟩
  letI := P.monoidal ⟨(pur).obj d⟩
  letI := Q.monoidal ⟨(pur).obj d⟩
  letI := P.symmetric ⟨(pur).obj d⟩
  letI := Q.symmetric ⟨(pur).obj d⟩
  letI := br b
  letI := br c
  letI := br d
  letI := hP f.toLoc
  letI := hP g.toLoc
  letI := hP (f ≫ g).toLoc
  letI := hP (f.toLoc ≫ g.toLoc)
  letI := hQ f.toLoc
  letI := hQ g.toLoc
  letI := hQ (f ≫ g).toLoc
  letI := hQ (f.toLoc ≫ g.toLoc)
  exact isMonoidal_pasteCell _ _ _ _ _ _ _ _ _
    (P.diagram.mapComp f.toLoc g.toLoc).hom.toNatTrans m n
    (Cat.Hom.toNatIso (Q.diagram.mapComp f.toLoc g.toLoc)).inv
    (hPc.isMonoidal_mapComp f.toLoc g.toLoc) hy hx
    (by
      haveI h₂ : NatTrans.IsMonoidal
          (F₁ := (Q.diagram.map (f.toLoc ≫ g.toLoc)).toFunctor)
          (F₂ := (Q.diagram.map f.toLoc).toFunctor ⋙ (Q.diagram.map g.toLoc).toFunctor)
          (Cat.Hom.toNatIso (Q.diagram.mapComp f.toLoc g.toLoc)).hom :=
        hQc.isMonoidal_mapComp f.toLoc g.toLoc
      infer_instance)

end Monoidal

/-- Solve the unit law of a comparison for the comparison. -/
private theorem scalarCell_solve_id {E : Type*} [Category* E] {x x' y w v : E} {g : x ⟶ y}
    {k : y ⟶ v} {m' : x ⟶ v} {e : x ⟶ x'} {m : x' ⟶ v} (p : y = w) (j : w ≅ v)
    (h : g ≫ k = m') (hk : k = eqToHom p ≫ j.hom) (hm : m' = e ≫ m) :
    g = e ≫ (m ≫ j.inv) ≫ eqToHom p.symm := by
  subst p hk hm
  have h' : g ≫ j.hom = e ≫ m := by simpa using h
  rw [← cancel_mono j.hom, h']
  simp

/-- Solve the composition law of a comparison for the comparison. -/
private theorem scalarCell_solve_comp {E : Type*} [Category* E] {x x' y w v a b : E} {g : x ⟶ y}
    {k : y ⟶ v} {m' : x ⟶ a} {e : x ⟶ x'} {m : x' ⟶ a} {n₁ : a ⟶ b} {n₂ : b ⟶ v}
    (p : y = w) (j : w ≅ v)
    (h : g ≫ k = m' ≫ n₁ ≫ n₂) (hk : k = eqToHom p ≫ j.hom) (hm : m' = e ≫ m) :
    g = e ≫ (m ≫ n₁ ≫ n₂ ≫ j.inv) ≫ eqToHom p.symm := by
  subst p hk hm
  have h' : g ≫ j.hom = (e ≫ m) ≫ n₁ ≫ n₂ := by simpa using h
  rw [← cancel_mono j.hom, h']
  simp

/-- Solve the restriction law for the composite comparison. -/
private theorem scalarCell_solve_res {E : Type*} [Category* E]
    {w0 w1 w2 x1 x2 y1 y2 w4 w4' w5 : E}
    (i : w1 ≅ w0) {M : w1 ⟶ x1} {e : w0 ⟶ w2} {A₁ : w2 ⟶ x1} {A₂ : x1 ⟶ x2} {A₃ : x2 ⟶ w5}
    {B₁ : w1 ⟶ y1} {B₂ : y1 ⟶ y2} {B₃ : y2 ⟶ w4} (q : w4 = w4')
    (j : w4' ≅ w5)
    (h : M ≫ A₂ ≫ A₃ = B₁ ≫ B₂ ≫ B₃ ≫ eqToHom q ≫ j.hom) (hM : M = i.hom ≫ e ≫ A₁) :
    i.inv ≫ B₁ ≫ B₂ ≫ B₃ = e ≫ (A₁ ≫ A₂ ≫ A₃ ≫ j.inv) ≫ eqToHom q.symm := by
  subst q hM
  have h' : i.hom ≫ e ≫ A₁ ≫ A₂ ≫ A₃ = B₁ ≫ B₂ ≫ B₃ ≫ j.hom := by simpa using h
  rw [← cancel_epi i.hom, i.hom_inv_id_assoc, ← cancel_mono j.hom]
  simp [h']

private theorem scalarCell_cancel_comp {E : Type*} [Category* E] {x a b v w : E} {g : x ⟶ w}
    {m : x ⟶ a} {n₁ : a ⟶ b} {n₂ : b ⟶ v} (j : w ≅ v) (h : g = m ≫ n₁ ≫ n₂ ≫ j.inv) :
    g ≫ j.hom = m ≫ n₁ ≫ n₂ := by
  subst h
  simp

private theorem scalarCell_id_square {E : Type*} [Category* E] {x y : E} {i : x ⟶ x}
    {k : y ⟶ y} {n m : x ⟶ y} (hi : i = 𝟙 x) (hk : k = 𝟙 y) (h : n = m) : i ≫ n = m ≫ k := by
  subst hi hk h
  simp

section Reindex

variable {B B' : Type*} [Category B] [Category B'] (k : B' ⥤ B)
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'})

private theorem reindex_mapId_hom_app (b : B') (z : F.obj ⟨k.obj b⟩) :
    ((k.toPseudofunctor.comp F).mapId ⟨b⟩).hom.toNatTrans.app z =
      eqToHom (congrArg (fun m : k.obj b ⟶ k.obj b => (F.map m.toLoc).toFunctor.obj z)
        (k.map_id b)) ≫ (F.mapId ⟨k.obj b⟩).hom.toNatTrans.app z := by
  change (F.map₂ _).toNatTrans.app z ≫ _ = _
  erw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app]
  rfl

private theorem reindex_mapComp_hom_app {a b c : B'} (f : a ⟶ b) (g : b ⟶ c)
    (z : F.obj ⟨k.obj a⟩) :
    ((k.toPseudofunctor.comp F).mapComp f.toLoc g.toLoc).hom.toNatTrans.app z =
      eqToHom (congrArg (fun m : k.obj a ⟶ k.obj c => (F.map m.toLoc).toFunctor.obj z)
        (k.map_comp f g)) ≫
      (F.mapComp (k.map f).toLoc (k.map g).toLoc).hom.toNatTrans.app z := by
  change (F.map₂ _).toNatTrans.app z ≫ _ = _
  erw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app]
  rfl

end Reindex

section Lift

variable (P Q : PicardStackDiagram (Grothendieck (scalarMonoids R)))
  (hP : P.Transition) (hQ : Q.Transition)
  (θ : (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).Hom
    (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor)
    (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection R).toFunctor hP)
    (PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection R).toFunctor hQ))

/-- The fibre functor over `b` of a morphism between the pure restrictions. -/
abbrev scalarPureApp (b : Cᵒᵖ) :
    P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩ ⥤
      Q.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩ :=
  (θ.toStrongTrans.app ⟨b⟩).toFunctor

/-- Scalar compatibility isomorphisms for a morphism between the pure restrictions: they are
monoidal and satisfy the unit, product and restriction laws. -/
@[blueprint "scalar_compatibility"]
structure ScalarCompatibility where
  /-- The compatibility isomorphism of the scalar `s` over `b`. -/
  iso (b : Cᵒᵖ) (s : R.obj b) :
    (P.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor ⋙
        scalarPureApp R P Q hP hQ θ b ≅
      scalarPureApp R P Q hP hQ θ b ⋙
        (Q.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor
  monoidal (b : Cᵒᵖ) (s : R.obj b) :
    letI := P.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := Q.monoidal ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := P.symmetric ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI := Q.symmetric ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩
    letI : (scalarPureApp R P Q hP hQ θ b).Braided := θ.braided ⟨b⟩
    letI := hP (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc
    letI := hQ (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc
    NatTrans.IsMonoidal (iso b s).hom
  one (b : Cᵒᵖ) (s : R.obj b) (hs : s = 1)
      (eP : (scal[b, s]) = 𝟙 _)
      (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩) :
    (iso b s).hom.app x ≫
        eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (Q.diagram.map k.toLoc).toFunctor.obj ((scalarPureApp R P Q hP hQ θ b).obj x)) eP) ≫
        (Q.diagram.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app _ =
      (scalarPureApp R P Q hP hQ θ b).map
        (eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (P.diagram.map k.toLoc).toFunctor.obj x) eP) ≫
          (P.diagram.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app x)
  mul (b : Cᵒᵖ) (s t u : R.obj b) (hu : u = s * t)
      (e : (scal[b, u]) = (scal[b, t]) ≫ (scal[b, s]))
      (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩) :
    (iso b u).hom.app x ≫
        eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (Q.diagram.map k.toLoc).toFunctor.obj ((scalarPureApp R P Q hP hQ θ b).obj x)) e) ≫
        (Q.diagram.mapComp (scal[b, t]).toLoc (scal[b, s]).toLoc).hom.toNatTrans.app _ =
      (scalarPureApp R P Q hP hQ θ b).map
        (eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj b =>
          (P.diagram.map k.toLoc).toFunctor.obj x) e) ≫
          (P.diagram.mapComp (scal[b, t]).toLoc (scal[b, s]).toLoc).hom.toNatTrans.app x) ≫
        (iso b s).hom.app ((P.diagram.map (scal[b, t]).toLoc).toFunctor.obj x) ≫
        (Q.diagram.map (scal[b, s]).toLoc).toFunctor.map ((iso b t).hom.app x)
  res {b c : Cᵒᵖ} (g : b ⟶ c) (s : R.obj b) (t : R.obj c) (ht : t = R.map g s)
      (e : (scal[b, s]) ≫ (pur).map g = (pur).map g ≫ (scal[c, t]))
      (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩) :
    (scalarPureApp R P Q hP hQ θ c).map
        ((P.diagram.mapComp (scal[b, s]).toLoc ((pur).map g).toLoc).inv.toNatTrans.app x ≫
          eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
            (P.diagram.map k.toLoc).toFunctor.obj x) e) ≫
          (P.diagram.mapComp ((pur).map g).toLoc (scal[c, t]).toLoc).hom.toNatTrans.app x) ≫
        (iso c t).hom.app ((P.diagram.map ((pur).map g).toLoc).toFunctor.obj x) ≫
        (Q.diagram.map (scal[c, t]).toLoc).toFunctor.map
          ((θ.toStrongTrans.naturality g.toLoc).hom.toNatTrans.app x) =
      (θ.toStrongTrans.naturality g.toLoc).hom.toNatTrans.app
          ((P.diagram.map (scal[b, s]).toLoc).toFunctor.obj x) ≫
        (Q.diagram.map ((pur).map g).toLoc).toFunctor.map ((iso b s).hom.app x) ≫
        (Q.diagram.mapComp (scal[b, s]).toLoc ((pur).map g).toLoc).inv.toNatTrans.app _ ≫
        eqToHom (congrArg (fun k : (pur).obj b ⟶ (pur).obj c =>
          (Q.diagram.map k.toLoc).toFunctor.obj ((scalarPureApp R P Q hP hQ θ b).obj x)) e) ≫
        (Q.diagram.mapComp ((pur).map g).toLoc (scal[c, t]).toLoc).hom.toNatTrans.app _

variable (σ : ScalarCompatibility R P Q hP hQ θ)

/-- The naturality cell of a pure restriction given by the morphism on the pure site. -/
private abbrev liftPure {b c : Cᵒᵖ} (g : b ⟶ c) :
    (P.diagram.map ((multiplicativeScalarRestrictionSection R).toFunctor.map g).toLoc).toFunctor ⋙
        scalarPureApp R P Q hP hQ θ c ⟶
      scalarPureApp R P Q hP hQ θ b ⋙
        (Q.diagram.map ((multiplicativeScalarRestrictionSection R).toFunctor.map g).toLoc).toFunctor :=
  (θ.toStrongTrans.naturality g.toLoc).hom.toNatTrans

private theorem liftPure_id (b : Cᵒᵖ) :
    scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (liftPure R P Q hP hQ θ) (𝟙 b) =
      scalarCellId R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ) b := by
  refine scalarCell_ext R _ _ _ (show (pur).map (𝟙 b) = 𝟙 ((pur).obj b) from
    CategoryTheory.Functor.map_id _ _) fun z => ?_
  have h : (liftPure R P Q hP hQ θ (𝟙 b)).app z ≫
      (((pur).toPseudofunctor.comp Q.diagram).mapId ⟨b⟩).hom.toNatTrans.app
        ((scalarPureApp R P Q hP hQ θ b).obj z) =
      (scalarPureApp R P Q hP hQ θ b).map
        ((((pur).toPseudofunctor.comp P.diagram).mapId ⟨b⟩).hom.toNatTrans.app z) := by
    refine (congrArg (fun k => k.toNatTrans.app z) (θ.toStrongTrans.naturality_id ⟨b⟩)).trans ?_
    change _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    exact (congrArg (fun k => _ ≫ k) (Category.comp_id _)).trans (Category.comp_id _)
  exact scalarCell_solve_id _ ((Cat.Hom.toNatIso (Q.diagram.mapId ⟨(pur).obj b⟩)).app
      ((scalarPureApp R P Q hP hQ θ b).obj z)) h
    (reindex_mapId_hom_app (pur) Q.diagram b _)
    ((congrArg (scalarPureApp R P Q hP hQ θ b).map
      (reindex_mapId_hom_app (pur) P.diagram b z)).trans (Functor.map_comp _ _ _))

private theorem liftPure_comp {a b c : Cᵒᵖ} (g : a ⟶ b) (g' : b ⟶ c) :
    scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (liftPure R P Q hP hQ θ) (g ≫ g') =
      scalarPaste R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftPure R P Q hP hQ θ) g)
        (scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftPure R P Q hP hQ θ) g') := by
  refine scalarCell_ext R _ _ _ (show (pur).map (g ≫ g') = (pur).map g ≫ (pur).map g' from
    CategoryTheory.Functor.map_comp _ _ _) fun z => ?_
  have h : (liftPure R P Q hP hQ θ (g ≫ g')).app z ≫
      (((pur).toPseudofunctor.comp Q.diagram).mapComp g.toLoc g'.toLoc).hom.toNatTrans.app
        ((scalarPureApp R P Q hP hQ θ a).obj z) =
      (scalarPureApp R P Q hP hQ θ c).map
        ((((pur).toPseudofunctor.comp P.diagram).mapComp g.toLoc g'.toLoc).hom.toNatTrans.app z) ≫
      (liftPure R P Q hP hQ θ g').app ((P.diagram.map ((pur).map g).toLoc).toFunctor.obj z) ≫
      (Q.diagram.map ((pur).map g').toLoc).toFunctor.map
        ((liftPure R P Q hP hQ θ g).app z) := by
    refine (congrArg (fun k => k.toNatTrans.app z)
      (θ.toStrongTrans.naturality_comp g.toLoc g'.toLoc)).trans ?_
    exact compSquare_drop_id _ _ _
  exact scalarCell_solve_comp _
    ((Cat.Hom.toNatIso (Q.diagram.mapComp ((pur).map g).toLoc ((pur).map g').toLoc)).app
      ((scalarPureApp R P Q hP hQ θ a).obj z)) h
    (reindex_mapComp_hom_app (pur) Q.diagram g g' _)
    ((congrArg (scalarPureApp R P Q hP hQ θ c).map
      (reindex_mapComp_hom_app (pur) P.diagram g g' z)).trans (Functor.map_comp _ _ _))

/-- The naturality cells of the scalars given by the compatibility isomorphisms. -/
private abbrev liftScalar (b : Cᵒᵖ) (s : R.obj b) :
    (P.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor ⋙
        scalarPureApp R P Q hP hQ θ b ⟶
      scalarPureApp R P Q hP hQ θ b ⋙
        (Q.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
          (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
        (Grothendieck.ι (scalarMonoids R) b).map
          (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)).toLoc).toFunctor :=
  (σ.iso b s).hom

private theorem liftScalar_one (b : Cᵒᵖ) :
    scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (liftScalar R P Q hP hQ θ σ) b 1 =
      scalarCellId R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ) b := by
  refine scalarCell_ext R _ _ _ (scalarHom_one R b) fun z => ?_
  exact scalarCell_solve_id _ ((Cat.Hom.toNatIso (Q.diagram.mapId ⟨(pur).obj b⟩)).app
      ((scalarPureApp R P Q hP hQ θ b).obj z)) (σ.one b 1 rfl (scalarHom_one R b) z) rfl
    (Functor.map_comp _ _ _)

private theorem liftScalar_mul (b : Cᵒᵖ) (s t : R.obj b) :
    scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (liftScalar R P Q hP hQ θ σ) b (s * t) =
      scalarPaste R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftScalar R P Q hP hQ θ σ) b t)
        (scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftScalar R P Q hP hQ θ σ) b s) := by
  refine scalarCell_ext R _ _ _ (scalarHom_mul R b s t) fun z => ?_
  exact scalarCell_solve_comp _
    ((Cat.Hom.toNatIso (Q.diagram.mapComp (scal[b, t]).toLoc (scal[b, s]).toLoc)).app
      ((scalarPureApp R P Q hP hQ θ b).obj z))
    (σ.mul b s t (s * t) rfl (scalarHom_mul R b s t) z) rfl (Functor.map_comp _ _ _)

private theorem liftScalar_pure {b c : Cᵒᵖ} (g : b ⟶ c) (s : R.obj b) :
    scalarPaste R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftScalar R P Q hP hQ θ σ) b s)
        (scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftPure R P Q hP hQ θ) g) =
      scalarPaste R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
        (scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftPure R P Q hP hQ θ) g)
        (scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
          (liftScalar R P Q hP hQ θ σ) c (R.map g s)) := by
  refine scalarCell_ext R _ _ _ (scalarHom_pure R g s) fun z => ?_
  exact scalarCell_solve_res
    ((scalarPureApp R P Q hP hQ θ c).mapIso
      ((Cat.Hom.toNatIso (P.diagram.mapComp (scal[b, s]).toLoc ((pur).map g).toLoc)).symm.app z))
    _ ((Cat.Hom.toNatIso (Q.diagram.mapComp ((pur).map g).toLoc
      (scal[c, R.map g s]).toLoc)).app ((scalarPureApp R P Q hP hQ θ b).obj z))
    (σ.res g s (R.map g s) rfl (scalarHom_pure R g s) z)
    ((Functor.map_comp _ _ _).trans (congrArg (fun k => _ ≫ k) (Functor.map_comp _ _ _)))

/-- The naturality cell of the lift at an arbitrary morphism. -/
private abbrev liftNat {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    (P.diagram.map f.toLoc).toFunctor ⋙ scalarPureApp R P Q hP hQ θ c ⟶
      scalarPureApp R P Q hP hQ θ b ⋙ (Q.diagram.map f.toLoc).toFunctor :=
  scalarLiftCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
    (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ) f

private theorem liftNat_isIso {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    IsIso (liftNat R P Q hP hQ θ σ f) := by
  have h := scalarLiftCell_eq R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
    (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ) f
  have h₁ : IsIso (liftPure R P Q hP hQ θ f.base) :=
    (Cat.Hom.toNatIso (θ.toStrongTrans.naturality f.base.toLoc)).isIso_hom
  have h₂ : IsIso (liftScalar R P Q hP hQ θ σ c f.fiber) := (σ.iso c f.fiber).isIso_hom
  have h₃ := @scalarPaste_isIso _ _ R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ) _ _ _
    (scalarPureCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftPure R P Q hP hQ θ) f.base)
    (scalarActCell R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftScalar R P Q hP hQ θ σ) c f.fiber) h₁ h₂
  rw [← h] at h₃
  exact h₃

private theorem liftNat_id (b : Cᵒᵖ) (z : P.diagram.obj ⟨(pur).obj b⟩) :
    (liftNat R P Q hP hQ θ σ (𝟙 ((pur).obj b))).app z ≫
        (Q.diagram.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app
          ((scalarPureApp R P Q hP hQ θ b).obj z) =
      (scalarPureApp R P Q hP hQ θ b).map
        ((P.diagram.mapId ⟨(pur).obj b⟩).hom.toNatTrans.app z) := by
  have h := congrArg (fun k => k.app z) (sigma_mk_injective
    (scalarLiftCell_id R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ)
      (liftPure_id R P Q hP hQ θ) (liftScalar_one R P Q hP hQ θ σ) b))
  exact (Iso.eq_comp_inv ((Cat.Hom.toNatIso (Q.diagram.mapId ⟨(pur).obj b⟩)).app
    ((scalarPureApp R P Q hP hQ θ b).obj z))).1 h

private theorem liftNat_comp {b c d : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c)
    (f' : (pur).obj c ⟶ (pur).obj d) (z : P.diagram.obj ⟨(pur).obj b⟩) :
    (liftNat R P Q hP hQ θ σ (f ≫ f')).app z ≫
        (Q.diagram.mapComp f.toLoc f'.toLoc).hom.toNatTrans.app
          ((scalarPureApp R P Q hP hQ θ b).obj z) =
      (scalarPureApp R P Q hP hQ θ d).map
          ((P.diagram.mapComp f.toLoc f'.toLoc).hom.toNatTrans.app z) ≫
        (liftNat R P Q hP hQ θ σ f').app ((P.diagram.map f.toLoc).toFunctor.obj z) ≫
        (Q.diagram.map f'.toLoc).toFunctor.map ((liftNat R P Q hP hQ θ σ f).app z) := by
  have h := congrArg (fun k => k.app z) (sigma_mk_injective
    (scalarLiftCell_comp R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ)
      (fun _ _ _ g g' => liftPure_comp R P Q hP hQ θ g g')
      (liftScalar_mul R P Q hP hQ θ σ)
      (fun _ _ g s => liftScalar_pure R P Q hP hQ θ σ g s) f f'))
  exact scalarCell_cancel_comp ((Cat.Hom.toNatIso (Q.diagram.mapComp f.toLoc f'.toLoc)).app
    ((scalarPureApp R P Q hP hQ θ b).obj z)) h

private theorem liftNat_monoidal (hPc : P.MonoidalCoherences hP) (hQc : Q.MonoidalCoherences hQ)
    {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    ScalarCellMonoidal R P Q hP hQ (scalarPureApp R P Q hP hQ θ) (fun b => θ.braided ⟨b⟩)
      ⟨f, liftNat R P Q hP hQ θ σ f⟩ := by
  rw [scalarLiftCell_eq R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
    (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ) f]
  exact scalarPaste_monoidal R P Q hP hQ _ _ hPc hQc _ _
    (θ.naturalityMonoidal f.base.toLoc) (σ.monoidal c f.fiber)

/-- The lift of a morphism between pure restrictions with scalar compatibility isomorphisms. -/
private noncomputable def scalarLift (hPc : P.MonoidalCoherences hP)
    (hQc : Q.MonoidalCoherences hQ) : P.Hom Q hP hQ where
  toStrongTrans := Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete
    P.diagram Q.diagram (fun X => scalarPureApp R P Q hP hQ θ X.as.base)
    (fun {X Y} f => @asIso _ _ _ _ (liftNat R P Q hP hQ θ σ (b := X.as.base) (c := Y.as.base) f.as)
      (liftNat_isIso R P Q hP hQ θ σ (b := X.as.base) (c := Y.as.base) f.as))
    (fun X z => liftNat_id R P Q hP hQ θ σ X.as.base z)
    (fun {X Y Z} f g z => liftNat_comp R P Q hP hQ θ σ (b := X.as.base) (c := Y.as.base)
      (d := Z.as.base) f.as g.as z)
  braided X := θ.braided ⟨X.as.base⟩
  naturalityMonoidal {X Y} f :=
    liftNat_monoidal R P Q hP hQ θ σ hPc hQc (b := X.as.base) (c := Y.as.base) f.as

private theorem scalarLift_pure {b c : Cᵒᵖ} (g : b ⟶ c) :
    liftNat R P Q hP hQ θ σ ((pur).map g) = liftPure R P Q hP hQ θ g :=
  sigma_mk_injective (i := (pur).map g)
    (scalarLiftCell_pure R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ)
      (liftScalar_one R P Q hP hQ θ σ) g)

private theorem scalarLift_scalar (b : Cᵒᵖ) (s : R.obj b) :
    liftNat R P Q hP hQ θ σ (scal[b, s]) = (σ.iso b s).hom := by
  refine sigma_mk_injective (i := scal[b, s])
    ((scalarLiftCell_factor R P.diagram Q.diagram (scalarPureApp R P Q hP hQ θ)
      (liftPure R P Q hP hQ θ) (liftScalar R P Q hP hQ θ σ) (𝟙 b) s (scal[b, s]) ?_).trans ?_)
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [liftPure_id, scalarId_paste]

/-- A morphism between the pure restrictions of two diagrams with monoidal coherences, together
with scalar compatibility isomorphisms, comes from a morphism of the diagrams: an invertible
monoidal modification identifies its pure restriction with the given morphism and carries its
naturality at each scalar to the given compatibility isomorphism. -/
@[blueprint "scalar_compatibility_lift"]
theorem exists_scalarCompatibility_lift (hPc : P.MonoidalCoherences hP)
    (hQc : Q.MonoidalCoherences hQ) :
    ∃ (cc : P.Hom Q hP hQ)
      (e : Pseudofunctor.StrongTrans.Modification
        (cc.reindex (multiplicativeScalarRestrictionSection R).toFunctor).toStrongTrans
        θ.toStrongTrans),
      (∀ X, IsIso (e.app X)) ∧
      (∀ X, letI := (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).monoidal X
        letI := (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor).monoidal X
        letI := (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).symmetric X
        letI := (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor).symmetric X
        letI := (cc.reindex (multiplicativeScalarRestrictionSection R).toFunctor).braided X
        letI := θ.braided X
        NatTrans.IsMonoidal (e.app X).toNatTrans) ∧
      ∀ (b : Cᵒᵖ) (s : R.obj b)
        (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩),
        (cc.toStrongTrans.naturality
            (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
                (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
              (Grothendieck.ι (scalarMonoids R) b).map
                (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                  s)).toLoc).hom.toNatTrans.app x ≫
          (Q.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
                (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
              (Grothendieck.ι (scalarMonoids R) b).map
                (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                  s)).toLoc).toFunctor.map ((e.app ⟨b⟩).toNatTrans.app x) =
        (e.app ⟨b⟩).toNatTrans.app
            ((P.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
                (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
              (Grothendieck.ι (scalarMonoids R) b).map
                (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                  s)).toLoc).toFunctor.obj x) ≫
          (σ.iso b s).hom.app x := by
  refine ⟨scalarLift R P Q hP hQ θ σ hPc hQc,
    { app := fun X => 𝟙 (θ.toStrongTrans.app X)
      naturality := fun {X Y} g => ?_ }, fun X => ?_, fun X => ?_, fun b s x => ?_⟩
  · apply Cat.Hom₂.ext
    ext z
    have h := congrArg (fun k => k.app z) (scalarLift_pure R P Q hP hQ θ σ g.as)
    exact scalarCell_id_square rfl
      ((Q.diagram.map ((pur).map g.as).toLoc).toFunctor.map_id _) h.symm
  · exact IsIso.id _
  · letI := P.monoidal ⟨(pur).obj X.as⟩
    letI := Q.monoidal ⟨(pur).obj X.as⟩
    letI := P.symmetric ⟨(pur).obj X.as⟩
    letI := Q.symmetric ⟨(pur).obj X.as⟩
    exact @NatTrans.IsMonoidal.id _ _ _ _ _ _ (scalarPureApp R P Q hP hQ θ X.as)
      (θ.braided ⟨X.as⟩).toMonoidal.toLaxMonoidal
  · have h := congrArg (fun k => k.app x) (scalarLift_scalar R P Q hP hQ θ σ b s)
    exact (scalarCell_id_square (E := Q.diagram.obj ⟨(pur).obj b⟩) rfl
      ((Q.diagram.map (scal[b, s]).toLoc).toFunctor.map_id _) h.symm).symm

end Lift


end HodgeAtoms.Stack
