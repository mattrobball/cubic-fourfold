module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

private lemma markedCurve_comp_left_hom (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {V : Scheme.{u}} {X Y Z : (P.fullsubcategory).obj (.mk (op V))}
    (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).hom.iso.hom.1.left.hom =
      α.hom.iso.hom.1.left.hom ≫ β.hom.iso.hom.1.left.hom := rfl

private lemma markedCurve_map_hom_fst (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {U V : Scheme.{u}} (g : V ⟶ U) {X Y : (P.fullsubcategory).obj (.mk (op U))} (α : X ⟶ Y) :
    ((P.fullsubcategory.map g.op.toLoc).toFunctor.map α).hom.iso.hom.1.left.hom ≫
        pullback.fst Y.obj.of.space.hom.hom (yoneda.map g) =
      pullback.fst X.obj.of.space.hom.hom (yoneda.map g) ≫ α.hom.iso.hom.1.left.hom :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurve_mapComp_left_hom (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T W V : Scheme.{u}} (u : W ⟶ T) (v : V ⟶ W)
    (G : (P.fullsubcategory).obj (.mk (op T))) :
    (((P.fullsubcategory.mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
      pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map v)) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) =
    pullback.fst G.obj.of.space.hom.hom (yoneda.map (v ≫ u)) := by
  have h1 : ((P.fullsubcategory.mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
      pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map v) =
      pullback.lift
        (pullback.fst G.obj.of.space.hom.hom (yoneda.map (v ≫ u)))
        (pullback.snd G.obj.of.space.hom.hom (yoneda.map (v ≫ u)) ≫ yoneda.map v)
        (by
          have h1 : yoneda.map v ≫ yoneda.map u = yoneda.map (v ≫ u) := (yoneda.map_comp v u).symm
          exact (pullback.condition (f := G.obj.of.space.hom.hom) (g := yoneda.map (v ≫ u))).trans
            ((congrArg _ h1.symm).trans (Category.assoc _ _ _).symm)) :=
    pullback.lift_fst _ _ _
  exact (congrArg (· ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map u)) h1).trans
    (pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurve_mapComp'_hom_left (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T W V : Scheme.{u}} (q' : V ⟶ T) (u : W ⟶ T) (v : V ⟶ W) (hvu : v ≫ u = q')
    (e : u.op.toLoc ≫ v.op.toLoc = q'.op.toLoc)
    (G : (P.fullsubcategory).obj (.mk (op T))) :
    (((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q'.op.toLoc e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
      pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map v)) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) =
      pullback.fst G.obj.of.space.hom.hom (yoneda.map q') := by
  subst hvu
  have he' : ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc (v ≫ u).op.toLoc e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom =
      ((P.fullsubcategory.map₂Iso (eqToIso e.symm)).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
        ((P.fullsubcategory.mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app G).hom.iso.hom.1.left.hom := rfl
  have hid : ((P.fullsubcategory.map₂Iso (eqToIso e.symm)).hom.toNatTrans.app G).hom.iso.hom.1.left.hom = 𝟙 _ := by
    have h2 : eqToIso e.symm = Iso.refl (u.op.toLoc ≫ v.op.toLoc) := rfl
    have h1 : (P.fullsubcategory.map₂Iso (eqToIso e.symm)).hom = 𝟙 _ := by
      rw [h2]
      exact P.fullsubcategory.map₂_id (u.op.toLoc ≫ v.op.toLoc)
    rw [h1]
    rfl
  rw [he', hid, Category.id_comp]
  exact markedCurve_mapComp_left_hom n u v G

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurve_mapComp'_inv_left (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T W V : Scheme.{u}} (q : V ⟶ T) (u : W ⟶ T) (v : V ⟶ W) (hvu : v ≫ u = q)
    (e : u.op.toLoc ≫ v.op.toLoc = q.op.toLoc)
    (G : (P.fullsubcategory).obj (.mk (op T))) :
    ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map q) =
    pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
      (yoneda.map v) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) := by
  have hhom := markedCurve_mapComp'_hom_left n q u v hvu e G
  have hinv :
      ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
        ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom =
      𝟙 _ := by
    have h1 :
        (P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G ≫
          (P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app G =
        𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app G)
        (P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv_hom_id
    exact (markedCurve_comp_left_hom n _ _).symm.trans (congrArg (fun t => t.hom.iso.hom.1.left.hom) h1)
  calc
    ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
        pullback.fst G.obj.of.space.hom.hom (yoneda.map q)
        = ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
            (((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
              pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
                (yoneda.map v)) ≫
            pullback.fst G.obj.of.space.hom.hom (yoneda.map u) :=
          congrArg _ hhom.symm
    _ = (((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
          ((P.fullsubcategory.mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom) ≫
          pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
            (yoneda.map v) ≫
          pullback.fst G.obj.of.space.hom.hom (yoneda.map u) := by
          simp only [Category.assoc]
    _ = pullback.fst ((P.fullsubcategory.map u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
          (yoneda.map v) ≫
          pullback.fst G.obj.of.space.hom.hom (yoneda.map u) := by
          rw [hinv, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurve_mapComp'_pair_left (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {Ui Uk V : Scheme.{u}}
    (fi : Ui ⟶ T) (fk : Uk ⟶ T) (q : V ⟶ T) (g : V ⟶ Ui) (h : V ⟶ Uk)
    (hg : g ≫ fi = q) (hh : h ≫ fk = q)
    (ehg : fi.op.toLoc ≫ g.op.toLoc = q.op.toLoc)
    (ehh : fk.op.toLoc ≫ h.op.toLoc = q.op.toLoc)
    (G : (P.fullsubcategory).obj (.mk (op T))) :
    (((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G ≫
      (P.fullsubcategory.mapComp' fk.op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G).hom.iso.hom.1.left.hom) ≫
      pullback.fst ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map h) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map fk) =
    pullback.fst ((P.fullsubcategory.map fi.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map g) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map fi) := by
  have h1 := (Category.assoc _ _ _).symm.trans (markedCurve_mapComp'_hom_left n q fk h hh ehh G)
  have h2 := markedCurve_mapComp'_inv_left n q fi g hg ehg G
  have hcomp := markedCurve_comp_left_hom n
    ((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G)
    ((P.fullsubcategory.mapComp' fk.op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G)
  calc
    (((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G ≫
      (P.fullsubcategory.mapComp' fk.op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G).hom.iso.hom.1.left.hom) ≫
      pullback.fst ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
        (yoneda.map h) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map fk)
        = (((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
            ((P.fullsubcategory.mapComp' fk.op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G).hom.iso.hom.1.left.hom) ≫
          pullback.fst ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
            (yoneda.map h) ≫
          pullback.fst G.obj.of.space.hom.hom (yoneda.map fk) := by
          rw [hcomp]
    _ = ((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
          (((P.fullsubcategory.mapComp' fk.op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
            pullback.fst ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
              (yoneda.map h) ≫
            pullback.fst G.obj.of.space.hom.hom (yoneda.map fk)) :=
          Category.assoc _ _ _
    _ = ((P.fullsubcategory.mapComp' fi.op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G).hom.iso.hom.1.left.hom ≫
          pullback.fst G.obj.of.space.hom.hom (yoneda.map q) := by
          rw [h1]
    _ = pullback.fst ((P.fullsubcategory.map fi.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
          (yoneda.map g) ≫
        pullback.fst G.obj.of.space.hom.hom (yoneda.map fi) := h2

private lemma markedCurve_toDescentData_hom_proj_transport (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T Ui Uk V : Scheme.{u}}
    (fi : Ui ⟶ T) (fk : Uk ⟶ T) (g : V ⟶ Ui) (h : V ⟶ Uk)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    {Xi : (P.fullsubcategory).obj (.mk (op Ui))}
    {Xk : (P.fullsubcategory).obj (.mk (op Uk))}
    (hXi : Xi = (P.fullsubcategory.map fi.op.toLoc).toFunctor.obj G)
    (hXk : Xk = (P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G)
    (φ : (P.fullsubcategory.map g.op.toLoc).toFunctor.obj Xi ⟶
         (P.fullsubcategory.map h.op.toLoc).toFunctor.obj Xk)
    (ψ : (P.fullsubcategory.map g.op.toLoc).toFunctor.obj
          ((P.fullsubcategory.map fi.op.toLoc).toFunctor.obj G) ⟶
         (P.fullsubcategory.map h.op.toLoc).toFunctor.obj
          ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G))
    (hφ : HEq φ ψ)
    (pk : Xk.obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (pi : Xi.obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (hpk : HEq pk (pullback.fst G.obj.of.space.hom.hom (yoneda.map fk)))
    (hpi : HEq pi (pullback.fst G.obj.of.space.hom.hom (yoneda.map fi)))
    (hmain :
      ψ.hom.iso.hom.1.left.hom ≫
        pullback.fst ((P.fullsubcategory.map fk.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
          (yoneda.map h) ≫
        pullback.fst G.obj.of.space.hom.hom (yoneda.map fk) =
      pullback.fst ((P.fullsubcategory.map fi.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom
          (yoneda.map g) ≫
        pullback.fst G.obj.of.space.hom.hom (yoneda.map fi)) :
    φ.hom.iso.hom.1.left.hom ≫
      pullback.fst Xk.obj.of.space.hom.hom (yoneda.map h) ≫ pk =
    pullback.fst Xi.obj.of.space.hom.hom (yoneda.map g) ≫ pi := by
  subst hXi hXk
  cases eq_of_heq hφ
  cases eq_of_heq hpk
  cases eq_of_heq hpi
  exact hmain

private lemma toDescentData_obj_eq {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ T)
    (G : F.obj (.mk (op T))) (i : ι) :
    ((F.toDescentData f).obj G).obj i = (F.map (f i).op.toLoc).toFunctor.obj G := rfl

private lemma toDescentData_hom_heq {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ T)
    (G : F.obj (.mk (op T)))
    {V : C} (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
    (hg : g ≫ f i = q) (hh : h ≫ f k = q)
    (ehg : (f i).op.toLoc ≫ g.op.toLoc = q.op.toLoc)
    (ehh : (f k).op.toLoc ≫ h.op.toLoc = q.op.toLoc) :
    HEq (((F.toDescentData f).obj G).hom q g h hg hh)
      ((F.mapComp' (f i).op.toLoc g.op.toLoc q.op.toLoc ehg).inv.toNatTrans.app G ≫
        (F.mapComp' (f k).op.toLoc h.op.toLoc q.op.toLoc ehh).hom.toNatTrans.app G) := by
  rw [Pseudofunctor.toDescentData_obj, Pseudofunctor.DescentData.ofObj_hom]
  rfl

private lemma markedCurve_toDescentData_hom_proj (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
    (hg : g ≫ f i = q) (hh : h ≫ f k = q) :
    ((((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh).hom.iso.hom.1.left.hom ≫
      pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
        (yoneda.map h) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) =
    pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj i).obj.of.space.hom.hom
        (yoneda.map g) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)) :=
  markedCurve_toDescentData_hom_proj_transport n (f i) (f k) g h G
    (toDescentData_obj_eq P.fullsubcategory f G i)
    (toDescentData_obj_eq P.fullsubcategory f G k)
    ((((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh)
    ((P.fullsubcategory.mapComp' (f i).op.toLoc g.op.toLoc q.op.toLoc
        (congrArg (fun m => m.op.toLoc) hg)).inv.toNatTrans.app G ≫
      (P.fullsubcategory.mapComp' (f k).op.toLoc h.op.toLoc q.op.toLoc
        (congrArg (fun m => m.op.toLoc) hh)).hom.toNatTrans.app G)
    (toDescentData_hom_heq P.fullsubcategory f G q i k g h hg hh
      (congrArg (fun m => m.op.toLoc) hg) (congrArg (fun m => m.op.toLoc) hh))
    (pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)))
    (pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)))
    HEq.rfl HEq.rfl
    (markedCurve_mapComp'_pair_left n (f i) (f k) q g h hg hh
      (congrArg (fun m => m.op.toLoc) hg) (congrArg (fun m => m.op.toLoc) hh) G)

set_option backward.isDefEq.respectTransparency false in
/-- For the any-genus pseudofunctor of n-marked curve families, local comparisons that respect
every descent transition and agree with the chosen component comparisons induce equal maps to
the global family's total space. -/
@[blueprint "marked_curve_descent_iso_global_projection"]
theorem markedCurveDescentIsoGlobalProjection (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D : (P.fullsubcategory).DescentData f)
    (G : (P.fullsubcategory).obj (.mk (op T)))
    (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
    (hg : g ≫ f i = q) (hh : h ≫ f k = q)
    (a : ∀ i, (D.obj i).obj.of.space.left.obj ⟶ G.obj.of.space.left.obj)
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i)
        (h : V ⟶ U k) (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        (D.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
            pullback.fst (D.obj k).obj.of.space.hom.hom (yoneda.map h) ≫ a k =
          pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i)
    (components : ∀ i, D.obj i ≅ (((P.fullsubcategory).toDescentData f).obj G).obj i)
    (hcomponent : ∀ i, ((components i).hom.hom).iso.hom.1.left.hom ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)) = a i) :
    (((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
        (((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh).hom.iso.hom.1.left.hom ≫
      pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
        (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) =
    ((D.hom q g h hg hh ≫
        (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom ≫
      pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
        (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) := by
  have hRHS :
      ((D.hom q g h hg hh ≫
          (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom ≫
        pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
          (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) =
      pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i := by
    have hcomp := markedCurve_comp_left_hom n (D.hom q g h hg hh)
      ((P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom)
    have hmap := markedCurve_map_hom_fst n h (components k).hom
    calc
      ((D.hom q g h hg hh ≫
          (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom ≫
        pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
          (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k))
          = (D.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
              (((P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom ≫
                pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
                  (yoneda.map h)) ≫
              pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) := by
            rw [hcomp]; simp only [Category.assoc]
      _ = (D.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
            (pullback.fst (D.obj k).obj.of.space.hom.hom (yoneda.map h) ≫
              ((components k).hom.hom).iso.hom.1.left.hom) ≫
            pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) := by
            rw [hmap]
      _ = (D.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
            pullback.fst (D.obj k).obj.of.space.hom.hom (yoneda.map h) ≫ a k := by
            rw [Category.assoc, hcomponent k]
      _ = pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i :=
            hcompat V q i k g h hg hh
  have hLHS :
      (((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
          (((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh).hom.iso.hom.1.left.hom ≫
        pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
          (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) =
      pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i := by
    have hcomp := markedCurve_comp_left_hom n
      ((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom)
      ((((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh)
    have hmap := markedCurve_map_hom_fst n g (components i).hom
    have hToDD := markedCurve_toDescentData_hom_proj n f G V q i k g h hg hh
    calc
      (((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
          (((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh).hom.iso.hom.1.left.hom ≫
        pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
          (yoneda.map h)) ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k))
          = ((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom).hom.iso.hom.1.left.hom ≫
              ((((P.fullsubcategory).toDescentData f).obj G).hom q g h hg hh).hom.iso.hom.1.left.hom ≫
              pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj k).obj.of.space.hom.hom
                (yoneda.map h) ≫
              pullback.fst G.obj.of.space.hom.hom (yoneda.map (f k)) := by
            rw [hcomp]; simp only [Category.assoc]
      _ = ((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom).hom.iso.hom.1.left.hom ≫
            pullback.fst ((((P.fullsubcategory).toDescentData f).obj G).obj i).obj.of.space.hom.hom
              (yoneda.map g) ≫
            pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)) := by
            rw [hToDD]
      _ = (pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫
            ((components i).hom.hom).iso.hom.1.left.hom) ≫
            pullback.fst G.obj.of.space.hom.hom (yoneda.map (f i)) := by
            rw [← Category.assoc, hmap]
      _ = pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g) ≫ a i := by
            rw [Category.assoc, hcomponent i]
  exact hLHS.trans hRHS.symm

end HodgeAtoms.Stack
