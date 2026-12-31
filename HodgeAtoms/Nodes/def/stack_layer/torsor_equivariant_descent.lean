module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.point_evaluation_descent
import HodgeAtoms.Nodes.«def».stack_layer.delooped_section_factorization
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

/-! # Descent of equivariant maps along torsor covers

Equivariant maps from a torsor to a coherent action are functors on the points of its total space.
A family of torsors over one torsor whose total spaces cover its total space satisfies descent for
them. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open SieveDescent

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The total category of torsors. -/
private abbrev Torsors : Type (u + 1) :=
  Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))

variable {C : Type*} [Category* C]

set_option backward.isDefEq.respectTransparency false in
/-- The labelled points of a functorial family of schemes with action. -/
private noncomputable def actionPoints (T : C ⥤ Mod (Over S) G.X) :
    C ⥤ (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u) where
  obj Y := schemeActionPoints G (T.obj Y).X
  map m := schemeActionPointsMap G (T.map m)
  map_id Y := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change x ≫ (T.map (𝟙 Y)).hom = x
    rw [T.map_id]
    exact Category.comp_id x
  map_comp m n := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change x ≫ (T.map (m ≫ n)).hom = (x ≫ (T.map m).hom) ≫ (T.map n).hom
    rw [T.map_comp]
    exact (Category.assoc _ _ _).symm

/-- The labelled points of the total space of a torsor. -/
private noncomputable abbrev torsorPoints :
    Torsors G ⥤ (Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u) :=
  actionPoints G (torsorTotalSpace G)

private lemma torsors_groupoid (U : Over S) :
    IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨op U⟩) := by
  change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma jointPoints_torsorPoints : JointPoints (torsorPoints G) := by
  rw [jointPoints_iff]
  intro Y Y' Z a a' c x x' h
  have := torsors_groupoid G
  let p := Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))
  let V : Over S := c.base.unop
  let x₀ : V ⟶ ((torsorTotalSpace G).obj Y).X := x
  let x₀' : V ⟶ ((torsorTotalSpace G).obj Y').X := x'
  have h₀ : x₀ ≫ ((torsorTotalSpace G).map a).hom = x₀' ≫ ((torsorTotalSpace G).map a').hom := h
  let π : ((torsorTotalSpace G).obj Y).X ⟶ Y.base := Y.fiber.π
  let π' : ((torsorTotalSpace G).obj Y').X ⟶ Y'.base := Y'.fiber.π
  have sa := torsorTotalSpaceCartesianSquare G a
  have sa' := torsorTotalSpaceCartesianSquare G a'
  let Y'' : Torsors G := ⟨V, ((quotientSlice G.X (Over.mk (𝟙 S))).map
    (x₀ ≫ π).op.toLoc).toFunctor.obj Y.fiber⟩
  let n : Y'' ⟶ Y := ⟨x₀ ≫ π, 𝟙 _⟩
  have sn := torsorTotalSpaceCartesianSquare G n
  have hb : p.map (n ≫ a) = (x₀' ≫ π') ≫ p.map a' := by
    have e : (x₀ ≫ π) ≫ a.base = (x₀' ≫ π') ≫ a'.base := by
      rw [Category.assoc, Category.assoc]
      refine (congrArg (x₀ ≫ ·) sa.w).symm.trans
        (Eq.trans ?_ (congrArg (x₀' ≫ ·) sa'.w))
      rw [← Category.assoc, ← Category.assoc, h₀]
    exact e
  let n' : Y'' ⟶ Y' := Functor.IsStronglyCartesian.map p (p.map a') a' hb (n ≫ a)
  have hn' : n' ≫ a' = n ≫ a := Functor.IsStronglyCartesian.fac p (p.map a') a' hb (n ≫ a)
  have hn'b : n'.base = x₀' ≫ π' := by
    have hl : p.IsHomLift (x₀' ≫ π') n' :=
      Functor.IsStronglyCartesian.map_isHomLift p (p.map a') a' hb (n ≫ a)
    exact (IsHomLift.eq_of_isHomLift (p := p) (a := Y'') (b := Y') (x₀' ≫ π') n').symm
  have sn' := torsorTotalSpaceCartesianSquare G n'
  let x'' : V ⟶ ((torsorTotalSpace G).obj Y'').X :=
    sn.lift x₀ (𝟙 V) (Category.id_comp (x₀ ≫ π)).symm
  have h₁ : x'' ≫ ((torsorTotalSpace G).map n).hom = x₀ := sn.lift_fst _ _ _
  have h₂ : x'' ≫ Y''.fiber.π = 𝟙 V := sn.lift_snd _ _ _
  have h₃ : x'' ≫ ((torsorTotalSpace G).map n').hom = x₀' := by
    refine sa'.hom_ext ?_ ?_
    · rw [Category.assoc, ← h₀, ← h₁, Category.assoc, ← Mod.comp_hom', ← Mod.comp_hom',
        ← (torsorTotalSpace G).map_comp, ← (torsorTotalSpace G).map_comp, hn']
    · refine (Category.assoc _ _ _).trans ((congrArg (x'' ≫ ·) sn'.w).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n'.base) h₂).trans ?_)
      exact (Category.id_comp _).trans hn'b
  refine ⟨Y'', n, n', x'', hn'.symm, h₁, h₃, ?_⟩
  intro W W' g k k' hk hx
  have hx' : x'' ≫ ((torsorTotalSpace G).map k).hom = x'' ≫ ((torsorTotalSpace G).map k').hom := hx
  have hb' : ∀ l : Y'' ⟶ W, l.base = x'' ≫ ((torsorTotalSpace G).map l).hom ≫ W.fiber.π := by
    intro l
    have sl := torsorTotalSpaceCartesianSquare G l
    refine Eq.trans ?_ (congrArg (x'' ≫ ·) sl.w).symm
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l.base) h₂).trans
      (Category.id_comp _))).symm
  have hkb : k.base = k'.base := by
    rw [hb' k, hb' k', ← Category.assoc, hx', Category.assoc]
  have hl : p.IsHomLift k.base k := inferInstanceAs (p.IsHomLift (p.map k) k)
  have hl' : p.IsHomLift k.base k' := by
    rw [hkb]
    exact inferInstanceAs (p.IsHomLift (p.map k') k')
  exact Functor.IsStronglyCartesian.ext p (p.map g) g k.base hk

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)

private lemma pull_map_eq {J J' E : Type*} [Category* J] [Category* J'] [Category* E] {Λ : J' ⥤ J}
    {M' : J' ⥤ E} {M : J ⥤ E} (hM : M' = Λ ⋙ M) {p r : J'} {p' r' : J} (hp : Λ.obj p = p')
    (hr : Λ.obj r = r') (g : p ⟶ r) (g' : p' ⟶ r')
    (hg : Λ.map g = eqToHom hp ≫ g' ≫ eqToHom hr.symm)
    (h : M'.obj p = M.obj p') (k : M'.obj r = M.obj r') :
    M'.map g = eqToHom h ≫ M.map g' ≫ eqToHom k.symm := by
  subst hM hp hr
  refine (CategoryTheory.conj_eqToHom_iff_heq _ _ h k).2 (heq_of_eq (congrArg M.map ?_))
  rw [hg]
  exact (Category.id_comp _).trans (Category.comp_id _)

private lemma label_conj {B : Type*} [Category* B] {P : B ⥤ Type u} {a b a' b' : PointLabels P}
    (g : a ⟶ b) (g' : a' ⟶ b') (h : a = a') (k : b = b')
    (e : g'.base = eqToHom (congrArg Grothendieck.base h).symm ≫ g.base ≫
      eqToHom (congrArg Grothendieck.base k)) : g = eqToHom h ≫ g' ≫ eqToHom k.symm := by
  subst h k
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact PointLabels.hom_ext _ _ (e.trans ((Category.id_comp _).trans (Category.comp_id _))).symm

variable {G}

private lemma precomp_obj {Q R : Mod (Over S) G.X} (a : Q ⟶ R) (x : CoherentEquivariantMaps G A R)
    {p : SchemeActionLabels G Q} {p' : SchemeActionLabels G R}
    (h : (schemeActionLabelsMap G a).obj p = p') :
    ((coherentEquivariantMapsPrecomp G A a).obj x).val.obj p = x.val.obj p' := by
  subst h; rfl

private lemma precomp_map {Q R : Mod (Over S) G.X} (a : Q ⟶ R) {x x' : CoherentEquivariantMaps G A R}
    (φ : x ⟶ x') {p : SchemeActionLabels G Q} {p' : SchemeActionLabels G R}
    (hp : (schemeActionLabelsMap G a).obj p = p') :
    ((coherentEquivariantMapsPrecomp G A a).map φ).val.app p =
      eqToHom (precomp_obj A a x hp) ≫ φ.val.app p' ≫ eqToHom (precomp_obj A a x' hp).symm := by
  subst hp
  exact (CategoryTheory.conj_eqToHom_iff_heq _ _ (precomp_obj A a x rfl) (precomp_obj A a x' rfl)).2 HEq.rfl

private lemma base_of_vertical {Q : Mod (Over S) G.X} {x x' : CoherentEquivariantMaps G A Q}
    (φ : x ⟶ x') (p : SchemeActionLabels G Q) :
    (φ.val.app p).base ≫ eqToHom (Functor.congr_obj x'.property p) =
      eqToHom (Functor.congr_obj x.property p) ≫ 𝟙 _ := by
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have hl : K.IsHomLift (𝟙 b) φ.val := φ.property
  have hp := congrArg (fun t => NatTrans.app t p) (IsHomLift.fac' K (𝟙 b) φ.val)
  have hp' : (φ.val.app p).base = eqToHom (Functor.congr_obj x.property p) ≫
      eqToHom (Functor.congr_obj x'.property p).symm := by
    refine hp.trans ?_
    rw [Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_app]
  refine (congrArg (· ≫ eqToHom (Functor.congr_obj x'.property p)) hp').trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (eqToHom (Functor.congr_obj x.property p) ≫ ·) ?_)
  exact eqToHom_trans _ _

private lemma exists_of_vertical {Q : Mod (Over S) G.X} {x x' : CoherentEquivariantMaps G A Q}
    (α : x.val ⟶ x'.val) (hα : ∀ p, (α.app p).base ≫ eqToHom (Functor.congr_obj x'.property p) =
      eqToHom (Functor.congr_obj x.property p) ≫ 𝟙 _) : ∃ φ : x ⟶ x', φ.val = α := by
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have hl : K.IsHomLift (𝟙 b) α := by
    refine IsHomLift.of_fac' K _ _ x.property x'.property ?_
    refine NatTrans.ext (funext fun p => ?_)
    rw [Category.id_comp, eqToHom_trans, eqToHom_app]
    refine (cancel_mono (eqToHom (Functor.congr_obj x'.property p))).1 ((hα p).trans ?_)
    rw [Category.comp_id]
    exact (eqToHom_trans _ _).symm
  exact ⟨⟨α, hl⟩, rfl⟩

variable (G)

private lemma label_eq (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) (q : ((actionPoints G T).obj Y').obj c)
    (q' : ((actionPoints G T).obj Y).obj c) (h : ((actionPoints G T).map m).app c q = q') :
    (schemeActionLabelsMap G (T.map m)).obj (PointLabels.mk c q) =
      (PointLabels.mk c q' : SchemeActionLabels G (T.obj Y)) := by
  subst h; rfl

private lemma eval_map (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    {x x' : CoherentEquivariantMaps G A (T.obj Y)} (φ : x ⟶ x')
    (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
    (q : ((actionPoints G T).obj Y').obj c) (q' : ((actionPoints G T).obj Y).obj c)
    (h : ((actionPoints G T).map m).app c q = q') :
    ((coherentEquivariantMapsPrecomp G A (T.map m)).map φ).val.app (PointLabels.mk c q) =
      eqToHom (precomp_obj A (T.map m) x (label_eq G T m c q q' h)) ≫
        φ.val.app (PointLabels.mk c q') ≫
          eqToHom (precomp_obj A (T.map m) x' (label_eq G T m c q q' h)).symm :=
  precomp_map A (T.map m) φ (label_eq G T m c q q' h)

/-- Equivariant maps out of a functorial family of schemes with action. -/
private noncomputable abbrev actionMaps (T : C ⥤ Mod (Over S) G.X) : Cᵒᵖ ⥤ Cat.{u + 1, u + 1} :=
  T.op ⋙ coherentEquivariantMapsFunctor G A

/-- An equivariant map as a functor on labelled points. -/
private noncomputable def evalFunctor (T : C ⥤ Mod (Over S) G.X) (Y : C) :
    (actionMaps G A T).obj (op Y) ⥤
      (PointLabels ((actionPoints G T).obj Y) ⥤ Pseudofunctor.Grothendieck A.action) :=
  (Functor.Fiber.fiberInclusion : CoherentEquivariantMaps G A (T.obj Y) ⥤ _)

private lemma eval_over (T : C ⥤ Mod (Over S) G.X) (Y : C) (x : (actionMaps G A T).obj (op Y)) :
    (evalFunctor G A T Y).obj x ⋙ Pseudofunctor.Grothendieck.forget A.action =
      Grothendieck.forget ((actionPoints G T).obj Y ⋙ discreteCat.{u, u}) := x.property

private lemma eval_lies (T : C ⥤ Mod (Over S) G.X) (Y : C) {x x' : (actionMaps G A T).obj (op Y)}
    (φ : x ⟶ x') (p : PointLabels ((actionPoints G T).obj Y)) :
    Lies (((evalFunctor G A T Y).map φ).app p) (Functor.congr_obj (eval_over G A T Y x) p)
      (Functor.congr_obj (eval_over G A T Y x') p) (𝟙 _) :=
  lies_iff.2 (base_of_vertical A φ p)

private lemma eval_faithful (T : C ⥤ Mod (Over S) G.X) (Y : C) :
    (evalFunctor G A T Y).Faithful :=
  inferInstanceAs (Functor.Fiber.fiberInclusion :
    CoherentEquivariantMaps G A (T.obj Y) ⥤ _).Faithful

private lemma eval_full (T : C ⥤ Mod (Over S) G.X) (Y : C) {x x' : (actionMaps G A T).obj (op Y)}
    (α : (evalFunctor G A T Y).obj x ⟶ (evalFunctor G A T Y).obj x')
    (hα : ∀ p, Lies (α.app p) (Functor.congr_obj (eval_over G A T Y x) p)
      (Functor.congr_obj (eval_over G A T Y x') p) (𝟙 _)) :
    ∃ φ : x ⟶ x', (evalFunctor G A T Y).map φ = α :=
  exists_of_vertical A α fun p => lies_iff.1 (hα p)

private lemma eval_ess (T : C ⥤ Mod (Over S) G.X) (Y : C)
    (N : PointLabels ((actionPoints G T).obj Y) ⥤ Pseudofunctor.Grothendieck A.action)
    (hN : N ⋙ Pseudofunctor.Grothendieck.forget A.action =
      Grothendieck.forget ((actionPoints G T).obj Y ⋙ discreteCat.{u, u})) :
    ∃ x, (evalFunctor G A T Y).obj x = N := ⟨⟨N, hN⟩, rfl⟩

private lemma eval_pull_obj (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    (x : (actionMaps G A T).obj (op Y)) (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
    (q : ((actionPoints G T).obj Y').obj c) (q' : ((actionPoints G T).obj Y).obj c)
    (h : ((actionPoints G T).map m).app c q = q') :
    ((evalFunctor G A T Y').obj (((actionMaps G A T).map m.op).toFunctor.obj x)).obj
      (PointLabels.mk c q) = ((evalFunctor G A T Y).obj x).obj (PointLabels.mk c q') :=
  precomp_obj A (T.map m) x (label_eq G T m c q q' h)

/-- The labels functor of a member of the family. -/
private noncomputable def evalLabels (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y) :
    PointLabels ((actionPoints G T).obj Y') ⥤ PointLabels ((actionPoints G T).obj Y) :=
  schemeActionLabelsMap G (T.map m)

private lemma evalLabels_obj (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) (q : ((actionPoints G T).obj Y').obj c)
    (q' : ((actionPoints G T).obj Y).obj c) (h : ((actionPoints G T).map m).app c q = q') :
    (evalLabels G T m).obj (PointLabels.mk c q) = PointLabels.mk c q' := label_eq G T m c q q' h

private lemma evalLabels_map (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    {p r : PointLabels ((actionPoints G T).obj Y')} (g : p ⟶ r) :
    ((evalLabels G T m).map g).base = g.base := rfl

private lemma eval_pull (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    (x : (actionMaps G A T).obj (op Y)) :
    (evalFunctor G A T Y').obj (((actionMaps G A T).map m.op).toFunctor.obj x) =
      evalLabels G T m ⋙ (evalFunctor G A T Y).obj x := rfl

private lemma eval_pull_arrow (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    (x : (actionMaps G A T).obj (op Y))
    {c c' : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (β : c ⟶ c')
    (q : ((actionPoints G T).obj Y').obj c) (r : ((actionPoints G T).obj Y').obj c')
    (h : ((actionPoints G T).obj Y').map β q = r)
    (q' : ((actionPoints G T).obj Y).obj c) (r' : ((actionPoints G T).obj Y).obj c')
    (h' : ((actionPoints G T).obj Y).map β q' = r')
    (hq : ((actionPoints G T).map m).app c q = q')
    (hr : ((actionPoints G T).map m).app c' r = r') :
    ((evalFunctor G A T Y').obj (((actionMaps G A T).map m.op).toFunctor.obj x)).map
        (PointLabels.homMk β h) =
      eqToHom (eval_pull_obj G A T m x c q q' hq) ≫
        ((evalFunctor G A T Y).obj x).map (PointLabels.homMk β h') ≫
          eqToHom (eval_pull_obj G A T m x c' r r' hr).symm :=
  pull_map_eq (eval_pull G A T m x) (evalLabels_obj G T m c q q' hq)
    (evalLabels_obj G T m c' r r' hr) _ _
    (label_conj _ _ (evalLabels_obj G T m c q q' hq) (evalLabels_obj G T m c' r r' hr)
      ((PointLabels.homMk_base β h').trans
        (((Category.id_comp _).trans (Category.comp_id _)).trans
          ((evalLabels_map G T m _).trans (PointLabels.homMk_base β h))).symm))
    (eval_pull_obj G A T m x c q q' hq) (eval_pull_obj G A T m x c' r r' hr)

private lemma eval_pull_map (T : C ⥤ Mod (Over S) G.X) {Y Y' : C} (m : Y' ⟶ Y)
    {x x' : (actionMaps G A T).obj (op Y)} (φ : x ⟶ x')
    (c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
    (q : ((actionPoints G T).obj Y').obj c) (q' : ((actionPoints G T).obj Y).obj c)
    (h : ((actionPoints G T).map m).app c q = q') :
    ((evalFunctor G A T Y').map (((actionMaps G A T).map m.op).toFunctor.map φ)).app
        (PointLabels.mk c q) =
      eqToHom (eval_pull_obj G A T m x c q q' h) ≫
        ((evalFunctor G A T Y).map φ).app (PointLabels.mk c q') ≫
          eqToHom (eval_pull_obj G A T m x' c q q' h).symm :=
  eval_map G A T m φ c q q' h

/-- Equivariant maps are the functors on points. -/
private noncomputable def actionEvaluation (T : C ⥤ Mod (Over S) G.X) :
    PointEvaluation (actionMaps G A T) (actionPoints G T) A.action where
  ev := evalFunctor G A T
  over := eval_over G A T
  lies Y _ _ φ p := eval_lies G A T Y φ p
  faithful := eval_faithful G A T
  full Y _ _ α hα := eval_full G A T Y α hα
  ess := eval_ess G A T
  pull_obj m x c q q' h := eval_pull_obj G A T m x c q q' h
  pull_arrow m x _ _ β q r h q' r' h' hq hr := eval_pull_arrow G A T m x β q r h q' r' h' hq hr
  pull_map m _ _ φ c q q' h := eval_pull_map G A T m φ c q q' h

/-- Equivariant maps out of torsors are the functors on points. -/
private noncomputable abbrev torsorEvaluation :
    PointEvaluation ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (torsorPoints G) A.action := actionEvaluation G A (torsorTotalSpace G)

set_option backward.isDefEq.respectTransparency false in
private lemma pointSieve_mem {U : Torsors G} {I : Type*} {y : I → Torsors G} (f : ∀ i, y i ⟶ U)
    (hS : Sieve.ofArrows _ (fun i => ((torsorTotalSpace G).map (f i)).hom) ∈
      (Scheme.fppfTopology.over S) ((torsorTotalSpace G).obj U).X)
    (V : Over S) (q : ((torsorPoints G).obj U).obj
      ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op V))) :
    pointSieve (torsorPoints G) f (yonedaGrp.obj G).singleObjSection.toFunctor q ∈
      (Scheme.fppfTopology.over S) V := by
  let q₀ : V ⟶ ((torsorTotalSpace G).obj U).X := q
  refine (Scheme.fppfTopology.over S).superset_covering ?_
    ((Scheme.fppfTopology.over S).pullback_stable q₀ hS)
  intro Z z hz
  obtain ⟨W, b, _, ⟨i⟩, e⟩ := hz
  refine (pointSieve_apply _ _ _ _).2 ⟨i, b, ?_⟩
  change b ≫ ((torsorTotalSpace G).map (f i)).hom = (1 : Z ⟶ G.X) • (z ≫ q₀)
  rw [one_smul]
  exact e

/-- **Equivariant maps descend along covers of torsors.** For a stack in groupoids with a coherent
action, a family of torsors over a torsor whose total spaces cover the total space satisfies
effective descent, and descent for arrows, for equivariant maps. -/
@[blueprint "torsor_equivariant_maps_descent"]
theorem torsor_equivariantMaps_descent (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsStack (Scheme.fppfTopology.over S)]
    {U : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))} {I : Type (u + 1)}
    {y : I → Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
    (f : ∀ i, y i ⟶ U)
    (hS : Sieve.ofArrows _ (fun i => ((torsorTotalSpace G).map (f i)).hom) ∈
      (Scheme.fppfTopology.over S) ((torsorTotalSpace G).obj U).X) :
    ((strictPseudofunctor ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      ).toDescentData f).Full ∧
    ((strictPseudofunctor ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      ).toDescentData f).EssSurj := by
  have hA : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
  let L := (yonedaGrp.obj G).singleObjSection.toFunctor
  have hL : (L.toPseudofunctor.comp A.action).IsStack (Scheme.fppfTopology.over S) := by
    change ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
      A.action).IsStack (Scheme.fppfTopology.over S)
    rw [A.restrict]
    infer_instance
  have hd : ∀ (V : Over S) (q : ((torsorPoints G).obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp A.action).toDescentData
        (fun i : (pointSieve (torsorPoints G) f L q).arrows.category =>
          i.obj.hom)).IsEquivalence := by
    intro V q
    refine Pseudofunctor.isEquivalence_toDescentData _ _ (J := Scheme.fppfTopology.over S) ?_
    rw [Sieve.ofArrows_category]
    exact pointSieve_mem G f hS V q
  have hs : ∀ c : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)), ∃ V : Over S,
      c = L.obj (op V) := fun c => ⟨c.base.unop, rfl⟩
  exact ⟨(torsorEvaluation G A).full_toDescentData (jointPoints_torsorPoints G)
      (sectionFactorization_singleObjSection _) hs hd,
    (torsorEvaluation G A).essSurj_toDescentData
      (fun Y => coherentEquivariantMapFibreGroupoid G A hF _) (jointPoints_torsorPoints G)
      (sectionFactorization_singleObjSection _) hs hd⟩

end HodgeAtoms.Stack
