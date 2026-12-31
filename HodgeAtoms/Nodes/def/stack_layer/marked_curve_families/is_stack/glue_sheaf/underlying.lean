module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying.presheaf_glue

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

section AnyGenusHelpers

variable (n : ℕ)

private lemma mcfa_over {V : Scheme.{u}} {X Y : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op V))}
    (α : X ⟶ Y) :
    α.iso.hom.1.left.hom ≫ Y.of.space.hom.hom = X.of.space.hom.hom :=
  congrArg InducedCategory.Hom.hom (Over.w α.iso.hom.1)

private lemma mcfa_map_fst {U V : Scheme.{u}} (g : V ⟶ U)
    {X Y : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op U))} (α : X ⟶ Y) :
    (((markedCurveFamiliesAnyGenus.{u} n).map g.op.toLoc).toFunctor.map α).iso.hom.1.left.hom ≫
        pullback.fst Y.of.space.hom.hom (yoneda.map g) =
      pullback.fst X.of.space.hom.hom (yoneda.map g) ≫ α.iso.hom.1.left.hom :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma mcfa_mapComp_left {T W V : Scheme.{u}} (u : W ⟶ T) (v : V ⟶ W)
    (G : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op T))) :
    ((((markedCurveFamiliesAnyGenus.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
        G).iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map u.op.toLoc).toFunctor.obj
        G).of.space.hom.hom (yoneda.map v)) ≫
      pullback.fst G.of.space.hom.hom (yoneda.map u) =
    pullback.fst G.of.space.hom.hom (yoneda.map (v ≫ u)) := by
  have h1 : (((markedCurveFamiliesAnyGenus.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
        G).iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map u.op.toLoc).toFunctor.obj
        G).of.space.hom.hom (yoneda.map v) =
      pullback.lift
        (pullback.fst G.of.space.hom.hom (yoneda.map (v ≫ u)))
        (pullback.snd G.of.space.hom.hom (yoneda.map (v ≫ u)) ≫ yoneda.map v)
        (by
          have h1 : yoneda.map v ≫ yoneda.map u = yoneda.map (v ≫ u) :=
            (yoneda.map_comp v u).symm
          exact (pullback.condition (f := G.of.space.hom.hom)
            (g := yoneda.map (v ≫ u))).trans
            ((congrArg _ h1.symm).trans (Category.assoc _ _ _).symm)) :=
    pullback.lift_fst _ _ _
  exact (congrArg (· ≫ pullback.fst G.of.space.hom.hom (yoneda.map u)) h1).trans
    (pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma mcfa_mapComp'_hom_left {T W V : Scheme.{u}} (q' : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q') (e : u.op.toLoc ≫ v.op.toLoc = q'.op.toLoc)
    (G : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op T))) :
    ((((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q'.op.toLoc e).hom.toNatTrans.app
        G).iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map u.op.toLoc).toFunctor.obj
        G).of.space.hom.hom (yoneda.map v)) ≫
      pullback.fst G.of.space.hom.hom (yoneda.map u) =
      pullback.fst G.of.space.hom.hom (yoneda.map q') := by
  subst hvu
  have he' : (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc (v ≫ u).op.toLoc
      e).hom.toNatTrans.app G).iso.hom.1.left.hom =
      (((markedCurveFamiliesAnyGenus.{u} n).map₂Iso (eqToIso e.symm)).hom.toNatTrans.app
        G).iso.hom.1.left.hom ≫
        (((markedCurveFamiliesAnyGenus.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
          G).iso.hom.1.left.hom := rfl
  have hid : (((markedCurveFamiliesAnyGenus.{u} n).map₂Iso (eqToIso e.symm)).hom.toNatTrans.app
      G).iso.hom.1.left.hom = 𝟙 _ := by
    have h2 : eqToIso e.symm = Iso.refl (u.op.toLoc ≫ v.op.toLoc) := rfl
    have h1 : ((markedCurveFamiliesAnyGenus.{u} n).map₂Iso (eqToIso e.symm)).hom = 𝟙 _ := by
      rw [h2]
      exact (markedCurveFamiliesAnyGenus.{u} n).map₂_id (u.op.toLoc ≫ v.op.toLoc)
    rw [h1]
    rfl
  rw [he', hid, Category.id_comp]
  exact mcfa_mapComp_left n u v G

set_option backward.isDefEq.respectTransparency false in
private lemma mcfa_mapComp'_inv_left {T W V : Scheme.{u}} (q : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q) (e : u.op.toLoc ≫ v.op.toLoc = q.op.toLoc)
    (G : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op T))) :
    (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
        G).iso.hom.1.left.hom ≫ pullback.fst G.of.space.hom.hom (yoneda.map q) =
    pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map u.op.toLoc).toFunctor.obj
        G).of.space.hom.hom (yoneda.map v) ≫
      pullback.fst G.of.space.hom.hom (yoneda.map u) := by
  have hhom := mcfa_mapComp'_hom_left n q u v hvu e G
  have hinv :
      (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
          G).iso.hom.1.left.hom ≫
        (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc
          e).hom.toNatTrans.app G).iso.hom.1.left.hom = 𝟙 _ := by
    have h1 :
        ((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
            G ≫
          ((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc
            e).hom.toNatTrans.app G = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app G)
        ((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv_hom_id
    exact congrArg (fun t => t.iso.hom.1.left.hom) h1
  rw [← hhom, ← Category.assoc, ← Category.assoc, hinv, Category.id_comp]

/-- The comparison `(v ≫ u)^* G ≅ v^* u^* G` on total spaces, followed by the first projection,
is the canonical map into `u^* G`. -/
private lemma mcfa_mapComp'_hom_fst {T W V : Scheme.{u}} (q : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q) (e : u.op.toLoc ≫ v.op.toLoc = q.op.toLoc)
    (G : (markedCurveFamiliesAnyGenus.{u} n).obj (.mk (op T))) :
    (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app
        G).iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map u.op.toLoc).toFunctor.obj
        G).of.space.hom.hom (yoneda.map v) =
    pullback.lift (pullback.fst G.of.space.hom.hom (yoneda.map q))
      (pullback.snd G.of.space.hom.hom (yoneda.map q) ≫ yoneda.map v)
      (by erw [pullback.condition]; subst hvu; rw [Functor.map_comp]; exact (Category.assoc _ _ _).symm) := by
  apply pullback.hom_ext
  · exact (mcfa_mapComp'_hom_left n q u v hvu e G).trans (pullback.lift_fst _ _ _).symm
  · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    have hc := pullback.condition (f := (((markedCurveFamiliesAnyGenus.{u} n).map
      u.op.toLoc).toFunctor.obj G).of.space.hom.hom) (g := yoneda.map v)
    have ho := mcfa_over n (((markedCurveFamiliesAnyGenus.{u} n).mapComp' u.op.toLoc v.op.toLoc
      q.op.toLoc e).hom.toNatTrans.app G)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map v) ho))

end AnyGenusHelpers

set_option backward.isDefEq.respectTransparency false in
/-- Glue the underlying fppf sheaves and compatible local markings of a descent datum of
marked curve families, before producing global sections for the markings. -/
@[blueprint "marked_curve_families_glue_sheaf_underlying"]
theorem markedCurveFamilies_glueSheafUnderlying (n : ℕ) {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (D : (markedCurveFamiliesAnyGenus.{u} n).DescentData f) :
    ∃ (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
      (a : ∀ i, (D.obj i).of.space.left.obj ⟶ X),
      Presheaf.IsSheaf Scheme.fppfTopology X ∧
      (∀ i, IsPullback (a i) (D.obj i).of.space.hom.hom π (yoneda.map (f i))) ∧
      (∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        (D.hom q g h hg hh).iso.hom.1.left.hom ≫
            pullback.fst (D.obj k).of.space.hom.hom (yoneda.map h) ≫ a k =
          pullback.fst (D.obj i).of.space.hom.hom (yoneda.map g) ≫ a i) ∧
      (∀ i j, ((D.obj i).of.marking j).hom ≫ a i ≫ π = yoneda.map (f i)) ∧
      ∀ (j : Fin n) (V : Scheme.{u}) (q : V ⟶ T) (i k : ι)
        (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        yoneda.map g ≫ ((D.obj i).of.marking j).hom ≫ a i =
          yoneda.map h ≫ ((D.obj k).of.marking j).hom ≫ a k := by
  have hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology ((D.obj i).of.space.left.obj) :=
    fun i => (isSheaf_iff_isSheaf_of_type _ _).mp (D.obj i).of.space.left.property.isSheaf
  have hDhom : ∀ {V : Scheme.{u}} {q q' : V ⟶ T} {i k : ι} {g : V ⟶ U i} {h : V ⟶ U k}
      (hg : g ≫ f i = q) (hh : h ≫ f k = q) (hg' : g ≫ f i = q') (hh' : h ≫ f k = q'),
      D.hom q g h hg hh = D.hom q' g h hg' hh' := by
    intro V q q' i k g h hg hh hg' hh'
    subst hg'
    subst hg
    rfl
  have hφ_snd : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k),
      (D.hom (g ≫ f i) g h rfl w.symm).iso.hom.1.left.hom ≫
          pullback.snd ((D.obj k).of.space.hom.hom) (yoneda.map h) =
        pullback.snd ((D.obj i).of.space.hom.hom) (yoneda.map g) :=
    fun V i k g h w => mcfa_over n (D.hom (g ≫ f i) g h rfl w.symm)
  have hφ_id : ∀ (V : Scheme.{u}) (i : ι) (g : V ⟶ U i),
      (D.hom (g ≫ f i) g g rfl rfl).iso.hom.1.left.hom = 𝟙 _ := by
    intro V i g
    erw [congrArg (fun t => t.iso.hom.1.left.hom) (D.hom_self (g ≫ f i) g rfl)]
    exact MarkedCurveFamily.id_left_hom _
  have hφ_comp : ∀ (V : Scheme.{u}) (i k l : ι) (g : V ⟶ U i) (h : V ⟶ U k) (e : V ⟶ U l)
      (w₁ : g ≫ f i = h ≫ f k) (w₂ : h ≫ f k = e ≫ f l),
      (D.hom (g ≫ f i) g h rfl w₁.symm).iso.hom.1.left.hom ≫
          (D.hom (h ≫ f k) h e rfl w₂.symm).iso.hom.1.left.hom =
        (D.hom (g ≫ f i) g e rfl (w₁.trans w₂).symm).iso.hom.1.left.hom := by
    intro V i k l g h e w₁ w₂
    have hconv : D.hom (h ≫ f k) h e rfl w₂.symm =
        D.hom (g ≫ f i) h e w₁.symm (w₂.symm.trans w₁.symm) :=
      hDhom rfl w₂.symm w₁.symm (w₂.symm.trans w₁.symm)
    rw [hconv]
    have hcomp := D.hom_comp (g ≫ f i) g h e rfl w₁.symm (w₂.symm.trans w₁.symm)
    have hleft := congrArg (fun t => t.iso.hom.1.left.hom) hcomp
    exact (MarkedCurveFamily.comp_left_hom _ _).symm.trans hleft
  have hφ_nat : ∀ (V V' : Scheme.{u}) (r : V' ⟶ V) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k),
      (D.hom ((r ≫ g) ≫ f i) (r ≫ g) (r ≫ h) rfl
          ((Category.assoc r h (f k)).trans ((congrArg (r ≫ ·) w.symm).trans
            (Category.assoc r g (f i)).symm))).iso.hom.1.left.hom ≫
          pullback.map ((D.obj k).of.space.hom.hom) (yoneda.map (r ≫ h))
            ((D.obj k).of.space.hom.hom) (yoneda.map h) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (yoneda.map_comp r h).symm) =
        pullback.map ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g))
            ((D.obj i).of.space.hom.hom) (yoneda.map g) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (yoneda.map_comp r g).symm) ≫
          (D.hom (g ≫ f i) g h rfl w.symm).iso.hom.1.left.hom := by
    intro V V' r i k g h w
    have hpull := D.pullHom_hom r (g ≫ f i) ((r ≫ g) ≫ f i)
      (Category.assoc r g (f i)).symm g h rfl w.symm (r ≫ g) (r ≫ h) rfl rfl
    have Htot :
        (D.hom ((r ≫ g) ≫ f i) (r ≫ g) (r ≫ h) rfl
          ((Category.assoc r h (f k)).trans ((congrArg (r ≫ ·) w.symm).trans
            (Category.assoc r g (f i)).symm))).iso.hom.1.left.hom =
        ((((markedCurveFamiliesAnyGenus.{u} n).mapComp' g.op.toLoc r.op.toLoc
            (r ≫ g).op.toLoc (by rfl)).hom.toNatTrans.app (D.obj i)).iso.hom.1.left.hom) ≫
          ((((markedCurveFamiliesAnyGenus.{u} n).map r.op.toLoc).toFunctor.map
            (D.hom (g ≫ f i) g h rfl w.symm)).iso.hom.1.left.hom) ≫
            ((((markedCurveFamiliesAnyGenus.{u} n).mapComp' h.op.toLoc r.op.toLoc
              (r ≫ h).op.toLoc (by rfl)).inv.toNatTrans.app (D.obj k)).iso.hom.1.left.hom) := by
      have hh := congrArg (fun t => t.iso.hom.1.left.hom) hpull
      exact hh.symm
    have eInv := mcfa_mapComp'_inv_left n (r ≫ h) h r rfl (by rfl) (D.obj k)
    have eMap := mcfa_map_fst n r (D.hom (g ≫ f i) g h rfl w.symm)
    have eHom := mcfa_mapComp'_hom_fst n (r ≫ g) g r rfl (by rfl) (D.obj i)
    have eLift : pullback.map ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g))
          ((D.obj i).of.space.hom.hom) (yoneda.map g) (𝟙 _) (yoneda.map r)
          (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (yoneda.map_comp r g).symm) =
        pullback.lift (pullback.fst ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g)))
          (pullback.snd ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g)) ≫ yoneda.map r)
          (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [pullback.map]
    have eHom2 :
        ((((markedCurveFamiliesAnyGenus.{u} n).mapComp' g.op.toLoc r.op.toLoc
            (r ≫ g).op.toLoc (by rfl)).hom.toNatTrans.app (D.obj i)).iso.hom.1.left.hom) ≫
          pullback.fst (((markedCurveFamiliesAnyGenus.{u} n).map g.op.toLoc).toFunctor.obj
            (D.obj i)).of.space.hom.hom (yoneda.map r) =
        pullback.map ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g))
          ((D.obj i).of.space.hom.hom) (yoneda.map g) (𝟙 _) (yoneda.map r)
          (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (yoneda.map_comp r g).symm) :=
      eHom.trans eLift.symm
    have hmapfst_k : pullback.map ((D.obj k).of.space.hom.hom) (yoneda.map (r ≫ h))
          ((D.obj k).of.space.hom.hom) (yoneda.map h) (𝟙 _) (yoneda.map r)
          (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (yoneda.map_comp r h).symm) ≫
          pullback.fst ((D.obj k).of.space.hom.hom) (yoneda.map h) =
        pullback.fst ((D.obj k).of.space.hom.hom) (yoneda.map (r ≫ h)) := by
      simp [pullback.map]
    have hmapsnd_k : pullback.map ((D.obj k).of.space.hom.hom) (yoneda.map (r ≫ h))
          ((D.obj k).of.space.hom.hom) (yoneda.map h) (𝟙 _) (yoneda.map r)
          (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (yoneda.map_comp r h).symm) ≫
          pullback.snd ((D.obj k).of.space.hom.hom) (yoneda.map h) =
        pullback.snd ((D.obj k).of.space.hom.hom) (yoneda.map (r ≫ h)) ≫ yoneda.map r := by
      simp [pullback.map]
    have hmapsnd_i : pullback.map ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g))
          ((D.obj i).of.space.hom.hom) (yoneda.map g) (𝟙 _) (yoneda.map r)
          (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (yoneda.map_comp r g).symm) ≫
          pullback.snd ((D.obj i).of.space.hom.hom) (yoneda.map g) =
        pullback.snd ((D.obj i).of.space.hom.hom) (yoneda.map (r ≫ g)) ≫ yoneda.map r := by
      simp [pullback.map]
    have hφ_snd' := hφ_snd V' i k (r ≫ g) (r ≫ h) (by rw [Category.assoc, Category.assoc, w])
    apply pullback.hom_ext
    · simp only [Category.assoc]
      erw [hmapfst_k, Htot]
      simp only [Category.assoc]
      erw [eInv, reassoc_of% eMap, reassoc_of% eHom2]
    · simp only [Category.assoc]
      erw [hmapsnd_k, reassoc_of% hφ_snd', hφ_snd V i k g h w, hmapsnd_i]
  obtain ⟨Y, p, a, hY, hpull, hcompat⟩ := fppfPresheafDescentGlue f hcover
    (fun i => (D.obj i).of.space.left.obj) (fun i => (D.obj i).of.space.hom.hom) hX
    (fun V i k g h w => (D.hom (g ≫ f i) g h rfl w.symm).iso.hom.1.left.hom)
    hφ_snd hφ_nat hφ_id hφ_comp
  have hcompat' : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      (D.hom q g h hg hh).iso.hom.1.left.hom ≫
          pullback.fst ((D.obj k).of.space.hom.hom) (yoneda.map h) ≫ a k =
        pullback.fst ((D.obj i).of.space.hom.hom) (yoneda.map g) ≫ a i := by
    intro V q i k g h hg hh
    subst hg
    exact hcompat V i k g h hh.symm
  refine ⟨Y, p, a, hY, hpull, hcompat', ?_, ?_⟩
  · intro i j
    have hm : ((D.obj i).of.marking j).hom ≫ (D.obj i).of.space.hom.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom ((D.obj i).of.marking_comp_hom j)
    erw [(hpull i).w, ← Category.assoc, hm, Category.id_comp]
  · intro j V q i k g h hg hh
    subst hg
    have hpres : ((((markedCurveFamiliesAnyGenus.{u} n).map g.op.toLoc).toFunctor.obj
          (D.obj i)).of.marking j).hom ≫
        (D.hom (g ≫ f i) g h rfl hh).iso.hom.1.left.hom =
      ((((markedCurveFamiliesAnyGenus.{u} n).map h.op.toLoc).toFunctor.obj
          (D.obj k)).of.marking j).hom :=
      congrArg InducedCategory.Hom.hom ((D.hom (g ≫ f i) g h rfl hh).iso.hom.2 j)
    have ha1 : ((((markedCurveFamiliesAnyGenus.{u} n).map g.op.toLoc).toFunctor.obj
          (D.obj i)).of.marking j).hom ≫
        pullback.fst ((D.obj i).of.space.hom.hom) (yoneda.map g) =
      yoneda.map g ≫ ((D.obj i).of.marking j).hom :=
      pullback.lift_fst _ _ _
    have ha2 : ((((markedCurveFamiliesAnyGenus.{u} n).map h.op.toLoc).toFunctor.obj
          (D.obj k)).of.marking j).hom ≫
        pullback.fst ((D.obj k).of.space.hom.hom) (yoneda.map h) =
      yoneda.map h ≫ ((D.obj k).of.marking j).hom :=
      pullback.lift_fst _ _ _
    have key := congrArg (· ≫ pullback.fst ((D.obj k).of.space.hom.hom) (yoneda.map h) ≫ a k)
      hpres
    simp only [Category.assoc] at key
    erw [← Category.assoc, ← ha1, Category.assoc, ← hcompat' V (g ≫ f i) i k g h rfl hh, key,
      ← Category.assoc, ha2, Category.assoc]

end HodgeAtoms.Stack
