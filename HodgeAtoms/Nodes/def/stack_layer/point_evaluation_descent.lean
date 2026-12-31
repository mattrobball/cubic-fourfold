module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.point_label_cover
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import StacksFrontier.CategoryTheory.FiberedCategory.Strictification

public section

open CategoryTheory Opposite Bicategory

universe w w' z v u v' u' v₁ u₁ t v₂ u₂

namespace HodgeAtoms.Stack

open SieveDescent

variable {B : Type u} [Category.{v} B] {T : Type u₁} [Category.{v₁} T]

/-- A strict diagram of categories whose objects are, compatibly, the functors on points over the
base and whose arrows are the vertical transformations. -/
structure PointEvaluation (K : Tᵒᵖ ⥤ Cat.{v₂, u₂}) (Q : T ⥤ B ⥤ Type w)
    (P : LocallyDiscrete B ⥤ᵖ Cat.{w', z}) where
  /-- The functor on points. -/
  ev : ∀ Y : T, K.obj (op Y) ⥤ (PointLabels (Q.obj Y) ⥤ Pseudofunctor.Grothendieck P)
  over : ∀ (Y : T) (x : K.obj (op Y)), (ev Y).obj x ⋙ Pseudofunctor.Grothendieck.forget P =
    Grothendieck.forget (Q.obj Y ⋙ discreteCat.{w, w})
  lies : ∀ (Y : T) {x x' : K.obj (op Y)} (φ : x ⟶ x') (p : PointLabels (Q.obj Y)),
    Lies (((ev Y).map φ).app p) (Functor.congr_obj (over Y x) p) (Functor.congr_obj (over Y x') p)
      (𝟙 _)
  faithful : ∀ Y, (ev Y).Faithful
  full : ∀ (Y : T) {x x' : K.obj (op Y)} (α : (ev Y).obj x ⟶ (ev Y).obj x'),
    (∀ p, Lies (α.app p) (Functor.congr_obj (over Y x) p) (Functor.congr_obj (over Y x') p)
      (𝟙 _)) → ∃ φ : x ⟶ x', (ev Y).map φ = α
  ess : ∀ (Y : T) (N : PointLabels (Q.obj Y) ⥤ Pseudofunctor.Grothendieck P),
    N ⋙ Pseudofunctor.Grothendieck.forget P =
      Grothendieck.forget (Q.obj Y ⋙ discreteCat.{w, w}) → ∃ x, (ev Y).obj x = N
  pull_obj : ∀ {Y Y' : T} (m : Y' ⟶ Y) (x : K.obj (op Y)) (c : B) (q : (Q.obj Y').obj c)
    (q' : (Q.obj Y).obj c), (Q.map m).app c q = q' →
      ((ev Y').obj ((K.map m.op).toFunctor.obj x)).obj (PointLabels.mk c q) =
        ((ev Y).obj x).obj (PointLabels.mk c q')
  pull_arrow : ∀ {Y Y' : T} (m : Y' ⟶ Y) (x : K.obj (op Y)) {c c' : B} (β : c ⟶ c')
    (q : (Q.obj Y').obj c) (r : (Q.obj Y').obj c') (h : (Q.obj Y').map β q = r)
    (q' : (Q.obj Y).obj c) (r' : (Q.obj Y).obj c') (h' : (Q.obj Y).map β q' = r')
    (hq : (Q.map m).app c q = q') (hr : (Q.map m).app c' r = r'),
      ((ev Y').obj ((K.map m.op).toFunctor.obj x)).map (PointLabels.homMk β h) =
        eqToHom (pull_obj m x c q q' hq) ≫ ((ev Y).obj x).map (PointLabels.homMk β h') ≫
          eqToHom (pull_obj m x c' r r' hr).symm
  pull_map : ∀ {Y Y' : T} (m : Y' ⟶ Y) {x x' : K.obj (op Y)} (φ : x ⟶ x') (c : B)
    (q : (Q.obj Y').obj c) (q' : (Q.obj Y).obj c) (h : (Q.map m).app c q = q'),
      ((ev Y').map ((K.map m.op).toFunctor.map φ)).app (PointLabels.mk c q) =
        eqToHom (pull_obj m x c q q' h) ≫ ((ev Y).map φ).app (PointLabels.mk c q') ≫
          eqToHom (pull_obj m x' c q q' h).symm

namespace PointEvaluation

variable {K : Tᵒᵖ ⥤ Cat.{v₂, u₂}} {Q : T ⥤ B ⥤ Type w} {P : LocallyDiscrete B ⥤ᵖ Cat.{w', z}}
  (e : PointEvaluation K Q P)

/-- An isomorphism whose inverse is the transport along `h : b = a` has hom the transport
along `h.symm`. -/
lemma comp_eq_of_iso {E : Type*} [Category* E] {a b : E} (i : a ≅ b) (h : b = a)
    (hi : i.inv = eqToHom h) : i.hom = eqToHom h.symm := by
  subst h
  rw [← cancel_mono i.inv, Iso.hom_inv_id, hi]
  simp

private lemma mapComp'_inv_app {X Y Z : T} (a : Y ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ X) (h : b ≫ a = c)
    (x : K.obj (op X)) :
    ∃ h' : (K.map b.op).toFunctor.obj ((K.map a.op).toFunctor.obj x) =
        (K.map c.op).toFunctor.obj x,
      ((strictPseudofunctor K).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app x = eqToHom h' := by
  subst h
  refine ⟨congrArg (fun F => F.toFunctor.obj x) (K.map_comp a.op b.op).symm, ?_⟩
  have h₁ : (strictPseudofunctor K).mapComp' a.op.toLoc b.op.toLoc (b ≫ a).op.toLoc rfl =
      (strictPseudofunctor K).mapComp a.op.toLoc b.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  exact (congrArg (fun i => i.inv.toNatTrans.app x) h₁).trans
    (strictPseudofunctor_mapComp_inv_app K a.op b.op x)

private lemma mapComp'_hom_app {X Y Z : T} (a : Y ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ X) (h : b ≫ a = c)
    (x : K.obj (op X)) :
    ∃ h' : (K.map c.op).toFunctor.obj x =
        (K.map b.op).toFunctor.obj ((K.map a.op).toFunctor.obj x),
      ((strictPseudofunctor K).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x = eqToHom h' := by
  obtain ⟨h', e'⟩ := mapComp'_inv_app (K := K) a b c h x
  exact ⟨h'.symm, comp_eq_of_iso ((Cat.Hom.toNatIso ((strictPseudofunctor K).mapComp' a.op.toLoc
    b.op.toLoc c.op.toLoc (by rw [← h]; rfl))).app x) h' e'⟩

private lemma ev_eqToHom {Y : T} {x x' : K.obj (op Y)} (h : x = x') (p : PointLabels (Q.obj Y)) :
    ((e.ev Y).map (eqToHom h)).app p = eqToHom (by rw [h]) := by
  subst h
  rw [eqToHom_refl, (e.ev Y).map_id]
  rfl

variable {U : T} {I : Type t} {y : I → T} {f : ∀ i, y i ⟶ U}

/-- The object of a descent datum at a member. -/
private def dobj (D : (strictPseudofunctor K).DescentData f) (i : I) : K.obj (op (y i)) := D.obj i

/-- The transition of a descent datum. -/
private def dhom (D : (strictPseudofunctor K).DescentData f) {Y : T} {i j : I}
    (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j) :
    (K.map m.op).toFunctor.obj (dobj D i) ⟶ (K.map m'.op).toFunctor.obj (dobj D j) :=
  D.hom (m ≫ f i) m m' rfl h.symm

private lemma hom_congr (D : (strictPseudofunctor K).DescentData f) {Y : T} {q q' : Y ⟶ U}
    (h : q = q') {i j : I} (m : Y ⟶ y i) (m' : Y ⟶ y j) (h₁ : m ≫ f i = q) (h₂ : m' ≫ f j = q) :
    D.hom q m m' h₁ h₂ = D.hom q' m m' (h₁.trans h) (h₂.trans h) := by
  subst h; rfl

private lemma dhom_self (D : (strictPseudofunctor K).DescentData f) {Y : T} {i : I}
    (m : Y ⟶ y i) : dhom D m m rfl = 𝟙 _ := D.hom_self (m ≫ f i) m rfl

private lemma dhom_comp (D : (strictPseudofunctor K).DescentData f) {Y : T} {i j k : I}
    (m : Y ⟶ y i) (m' : Y ⟶ y j) (m'' : Y ⟶ y k) (h : m ≫ f i = m' ≫ f j)
    (h' : m' ≫ f j = m'' ≫ f k) :
    dhom D m m' h ≫ dhom D m' m'' h' = dhom D m m'' (h.trans h') :=
  (congrArg (dhom D m m' h ≫ ·) (hom_congr D h.symm m' m'' rfl h'.symm)).trans
    (D.hom_comp (m ≫ f i) m m' m'' rfl h.symm (h'.symm.trans h.symm))

private lemma dhom_pull (D : (strictPseudofunctor K).DescentData f) {Y Y' : T} {i j : I}
    (n : Y' ⟶ Y) (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j)
    (nm : Y' ⟶ y i) (nm' : Y' ⟶ y j) (hm : n ≫ m = nm) (hm' : n ≫ m' = nm')
    (h' : nm ≫ f i = nm' ≫ f j) :
    ∃ k₁ k₂, dhom D nm nm' h' =
      eqToHom k₁ ≫ (K.map n.op).toFunctor.map (dhom D m m' h) ≫ eqToHom k₂ := by
  have hp := D.pullHom_hom n (m ≫ f i) (nm ≫ f i) (by rw [← hm, Category.assoc]) m m' rfl h.symm
    nm nm' hm hm'
  obtain ⟨k₁, e₁⟩ := mapComp'_hom_app (K := K) m n nm hm (D.obj i)
  obtain ⟨k₂, e₂⟩ := mapComp'_inv_app (K := K) m' n nm' hm' (D.obj j)
  refine ⟨k₁, k₂, hp.symm.trans ?_⟩
  exact congrArg₂ (fun a b => a ≫ (K.map n.op).toFunctor.map (dhom D m m' h) ≫ b) e₁ e₂

private lemma ofObj_hom (x : K.obj (op U)) {Y : T} {i j : I} (m : Y ⟶ y i) (m' : Y ⟶ y j)
    (h : m ≫ f i = m' ≫ f j) :
    ∃ k : (K.map m.op).toFunctor.obj ((K.map (f i).op).toFunctor.obj x) =
        (K.map m'.op).toFunctor.obj ((K.map (f j).op).toFunctor.obj x),
      dhom (((strictPseudofunctor K).toDescentData f).obj x) m m' h = eqToHom k := by
  obtain ⟨k₁, e₁⟩ := mapComp'_inv_app (K := K) (f i) m (m ≫ f i) rfl x
  obtain ⟨k₂, e₂⟩ := mapComp'_hom_app (K := K) (f j) m' (m ≫ f i) h.symm x
  refine ⟨k₁.trans k₂, Eq.trans ?_ (eqToHom_trans k₁ k₂)⟩
  exact congrArg₂ (fun a b => a ≫ b) e₁ e₂

/-- The transition of a descent datum at a point. -/
private def transAt (D : (strictPseudofunctor K).DescentData f) {Y : T} (i j : I)
    (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j) (c : B) (x : (Q.obj Y).obj c)
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c) (h₁ : (Q.map m).app c x = q)
    (h₂ : (Q.map m').app c x = q') :
    ((e.ev (y i)).obj (dobj D i)).obj (PointLabels.mk c q) ⟶
      ((e.ev (y j)).obj (dobj D j)).obj (PointLabels.mk c q') :=
  eqToHom (e.pull_obj m (dobj D i) c x q h₁).symm ≫
    ((e.ev Y).map (dhom D m m' h)).app (PointLabels.mk c x) ≫
      eqToHom (e.pull_obj m' (dobj D j) c x q' h₂)

section aux

variable {E : Type*} [Category* E]

private lemma map_trans_aux {a b c d a' c' d' b' : E} (h₁ : a = b)
    (g : b ⟶ c) (h₂ : c = d) (k : d ⟶ d') (k' : c ⟶ c') (h₃ : c' = d')
    (hk : k' = eqToHom h₂ ≫ k ≫ eqToHom h₃.symm) (l : a ⟶ a') (l' : b ⟶ b') (h₄ : a' = b')
    (hl : l' = eqToHom h₁.symm ≫ l ≫ eqToHom h₄) (g' : b' ⟶ c') (hg : l' ≫ g' = g ≫ k') :
    (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ k = l ≫ eqToHom h₄ ≫ g' ≫ eqToHom h₃ := by
  subst h₁ h₂ h₃ h₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hk hl hg ⊢
  subst hk hl
  exact hg.symm

private lemma nat_aux {a b a' b' d d' : E} (h : a = b) (k : b ⟶ b') (h' : a' = b')
    (k' : a ⟶ a') (hk : k' = eqToHom h ≫ k ≫ eqToHom h'.symm) (g : b ⟶ d) (g' : b' ⟶ d')
    (l : d ⟶ d') (hg : k ≫ g' = g ≫ l) :
    k' ≫ eqToHom h' ≫ g' = (eqToHom h ≫ g) ≫ l := by
  subst h h' hk
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hg

private lemma comm_aux {a b c d a' b' c' d' : E} (h₁ : a = a') (h₂ : b = b') (φ : a ⟶ b)
    {a₁ : E} (ha : a' = a₁) (g : a₁ ⟶ b') (hφ : φ = eqToHom h₁ ≫ (eqToHom ha ≫ g) ≫ eqToHom h₂.symm)
    (t : b ⟶ d) (h₃ : d = d') (s : a₁ ⟶ c') (hs : ∃ k, s = eqToHom k) (g' : c' ⟶ d')
    (hg : s ≫ g' = g ≫ eqToHom h₂.symm ≫ t ≫ eqToHom h₃) {b₁ : E} (h₄ : c = b₁) (h₅ : b₁ = c')
    (hac : a = c) (ψ : c ⟶ d) (hψ : ψ = eqToHom h₄ ≫ (eqToHom h₅ ≫ g') ≫ eqToHom h₃.symm) :
    φ ≫ t = eqToHom hac ≫ ψ := by
  obtain ⟨k, rfl⟩ := hs
  subst h₁ h₂ ha h₃ hac h₅ h₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ hg hψ ⊢
  rw [hφ, hψ, hg]

private lemma full_aux {a b c d a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : E} (α : a₁ ⟶ b₁) (β : c₁ ⟶ d₁)
    (A : a ⟶ b) (C : c ⟶ d) (h₁ : a = a₁) (h₂ : b = b₁) (h₃ : c = c₁) (h₄ : d = d₁)
    (hA : A = eqToHom h₁ ≫ α ≫ eqToHom h₂.symm) (hC : C = eqToHom h₃ ≫ β ≫ eqToHom h₄.symm)
    (hbd : b = d) (hac : a = c) (hh : A ≫ eqToHom hbd = eqToHom hac ≫ C)
    (ha : a₂ = a₁) (hb : b₁ = b₂) (hc : c₂ = c₁) (hd : d₁ = d₂) (s : a₂ ⟶ c₂) (s' : b₂ ⟶ d₂)
    (hs : ∃ k, s = eqToHom k) (hs' : ∃ k, s' = eqToHom k) :
    s ≫ eqToHom hc ≫ β ≫ eqToHom hd = (eqToHom ha ≫ α ≫ eqToHom hb) ≫ s' := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨k', rfl⟩ := hs'
  subst h₁ h₂ h₃ h₄ ha hb hc hd hbd hac
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hA hC hh ⊢
  rw [← hA, ← hC, hh]

end aux

private lemma homMk_id_eq {F : B ⥤ Type w} (N : PointLabels F ⥤ Pseudofunctor.Grothendieck P)
    {c : B} {q q' : F.obj c} (h : F.map (𝟙 c) q = q') :
    ∃ k, N.map (PointLabels.homMk (𝟙 c) h) = eqToHom k := by
  have hid : F.map (𝟙 c) q = q := by rw [F.map_id]; rfl
  have e' : q = q' := hid.symm.trans h
  subst e'
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, ← N.map_id]
  exact congrArg N.map (PointLabels.hom_ext _ _ (PointLabels.homMk_base _ _))

/-- The descent data on points of a descent datum. -/
private def pointDescent (D : (strictPseudofunctor K).DescentData f) :
    PointDescent Q f (Pseudofunctor.Grothendieck P) where
  obj i c q := ((e.ev (y i)).obj (dobj D i)).obj (PointLabels.mk c q)
  map i {c c'} β q q' h := ((e.ev (y i)).obj (dobj D i)).map (PointLabels.homMk β h)
  map_id i {c} q h := (congrArg ((e.ev (y i)).obj (dobj D i)).map
    (PointLabels.hom_ext _ _ (PointLabels.homMk_base _ _))).trans
      (((e.ev (y i)).obj (dobj D i)).map_id _)
  map_comp i {c c' c''} β β' q q' q'' h h' h'' :=
    (((e.ev (y i)).obj (dobj D i)).map_comp _ _).symm.trans
      (congrArg ((e.ev (y i)).obj (dobj D i)).map (PointLabels.hom_ext _ _
        ((congrArg₂ (· ≫ ·) (PointLabels.homMk_base _ _) (PointLabels.homMk_base _ _)).trans
          (PointLabels.homMk_base _ _).symm)))
  trans i j m m' h c x q q' h₁ h₂ := e.transAt D i j m m' h c x q q' h₁ h₂
  trans_naturality {Y} i j m m' h {c c'} β x x' hx q q' h₁ h₂ r r' h₃ h₄ h₅ h₆ :=
    map_trans_aux _ _ _ _ _ _ (e.pull_arrow m' (dobj D j) β x x' hx q' r' h₆ h₂ h₄) _ _ _
      (e.pull_arrow m (dobj D i) β x x' hx q r h₅ h₁ h₃) _
      (((e.ev _).map (dhom D m m' h)).naturality (PointLabels.homMk β hx))
  trans_self i m c x q h := by
    unfold transAt
    rw [dhom_self, (e.ev _).map_id, NatTrans.id_app, Category.id_comp, eqToHom_trans, eqToHom_refl]
  trans_comp i j k m m' m'' h h' c x q q' q'' h₁ h₂ h₃ := by
    unfold transAt
    rw [← dhom_comp D m m' m'' h h', (e.ev _).map_comp, NatTrans.comp_app]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  trans_pull {Y Y'} n i j m m' h nm nm' hm hm' h' c x' x hx q q' h₁ h₂ h₃ h₄ := by
    obtain ⟨k₁, k₂, hp⟩ := dhom_pull D n m m' h nm nm' hm hm' h'
    unfold transAt
    rw [hp, (e.ev _).map_comp, (e.ev _).map_comp, NatTrans.comp_app, NatTrans.comp_app,
      e.ev_eqToHom, e.ev_eqToHom, e.pull_map n _ c x' x hx]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private lemma pointDescent_isOver (D : (strictPseudofunctor K).DescentData f) :
    (e.pointDescent D).IsOver f where
  base_eq i c q := Functor.congr_obj (e.over (y i) (dobj D i)) (PointLabels.mk c q)
  map i _ _ β _ _ h := (Lies.map (e.over (y i) (dobj D i)) (PointLabels.homMk β h)).of_eq
    (PointLabels.homMk_base β h)
  trans {Y} _ _ _ _ _ c x _ _ _ _ :=
    ((Lies.eqToHom _ _ (Functor.congr_obj (e.over Y _) (PointLabels.mk c x))).comp
      ((e.lies Y _ (PointLabels.mk c x)).comp (Lies.eqToHom _ _ _))).of_eq
        ((Category.id_comp _).trans (Category.id_comp _))

variable {C : Type u'} [Category.{v'} C] {L : Cᵒᵖ ⥤ B} [∀ b, IsGroupoid (P.obj b)]

include e in
/-- Descent for functors on points, effective part. -/
theorem essSurj_toDescentData (hK : ∀ Y : T, IsGroupoid (K.obj (op Y))) (hQ : JointPoints Q)
    (hL : SectionFactorization L) (hs : ∀ c : B, ∃ V : C, c = L.obj (op V))
    (hd : ∀ (V : C) (q : (Q.obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp P).toDescentData
        (fun i : (pointSieve Q f L q).arrows.category => i.obj.hom)).IsEquivalence) :
    ((strictPseudofunctor K).toDescentData f).EssSurj := by
  refine ⟨fun D => ?_⟩
  obtain ⟨N, hN, α, hα, hα₁, hα₂⟩ :=
    PointDescent.exists_functor L hQ hL hs hd (e.pointDescent D) (e.pointDescent_isOver D)
  obtain ⟨x, rfl⟩ := e.ess U N hN
  have hφ : ∀ i, ∃ φ : (K.map (f i).op).toFunctor.obj x ⟶ dobj D i, ∀ (c : B)
      (q : (Q.obj (y i)).obj c), ((e.ev (y i)).map φ).app (PointLabels.mk c q) =
        eqToHom (e.pull_obj (f i) x c q _ rfl) ≫ α i c q := by
    intro i
    obtain ⟨φ, hφ⟩ := e.full (y i) (x := (K.map (f i).op).toFunctor.obj x) (x' := dobj D i)
      { app := fun p => eqToHom (e.pull_obj (f i) x p.base p.fiber.down.as _ rfl) ≫
          α i p.base p.fiber.down.as
        naturality := fun p p' g => by
          have hg : g = PointLabels.homMk g.base (PointLabels.map_eq g) :=
            PointLabels.hom_ext _ _ (PointLabels.homMk_base _ _).symm
          refine (congrArg (fun s => ((e.ev (y i)).obj ((K.map (f i).op).toFunctor.obj x)).map s ≫
            eqToHom (e.pull_obj (f i) x p'.base p'.fiber.down.as _ rfl) ≫
              α i p'.base p'.fiber.down.as) hg).trans (Eq.trans ?_ (congrArg (fun s =>
                (eqToHom (e.pull_obj (f i) x p.base p.fiber.down.as _ rfl) ≫
                  α i p.base p.fiber.down.as) ≫ ((e.ev (y i)).obj (dobj D i)).map s) hg.symm))
          exact nat_aux _ _ _ _ (e.pull_arrow (f i) x g.base p.fiber.down.as p'.fiber.down.as
              (PointLabels.map_eq g) _ _ (by rw [← point_naturality, PointLabels.map_eq g]) rfl rfl)
            _ _ _ (hα₁ i g.base p.fiber.down.as p'.fiber.down.as (PointLabels.map_eq g)
              (by rw [← point_naturality, PointLabels.map_eq g])) }
      (fun p => ((Lies.eqToHom _ _ (Functor.congr_obj hN _)).comp
        (hα i p.base p.fiber.down.as)).of_eq (Category.id_comp _))
    exact ⟨φ, fun c q => congrArg (fun s => NatTrans.app s (PointLabels.mk c q)) hφ⟩
  choose φ hφ using hφ
  have hi : ∀ i, IsIso (φ i) := fun i => (hK (y i)).all_isIso (φ i)
  have hc : ∀ {Y : T} {i j : I} (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j),
      (K.map m.op).toFunctor.map (φ i) ≫ dhom D m m' h =
        dhom (((strictPseudofunctor K).toDescentData f).obj x) m m' h ≫
          (K.map m'.op).toFunctor.map (φ j) := by
    intro Y i j m m' h
    obtain ⟨k, hk⟩ := ofObj_hom (K := K) x m m' h
    suffices h₀ : (K.map m.op).toFunctor.map (φ i) ≫ dhom D m m' h =
        eqToHom k ≫ (K.map m'.op).toFunctor.map (φ j) from
      h₀.trans (congrArg (· ≫ (K.map m'.op).toFunctor.map (φ j)) hk.symm)
    have := e.faithful Y
    refine (e.ev Y).map_injective (NatTrans.ext (funext fun p => ?_))
    have h₁ := e.pull_map m (φ i) p.base p.fiber.down.as _ rfl
    have h₂ := e.pull_map m' (φ j) p.base p.fiber.down.as _ rfl
    rw [hφ] at h₁ h₂
    have h' : (Q.obj U).map (𝟙 p.base)
        ((Q.map (f i)).app p.base ((Q.map m).app p.base p.fiber.down.as)) =
          (Q.map (f j)).app p.base ((Q.map m').app p.base p.fiber.down.as) := by
      rw [point_restrict_id, ← point_map_comp, h, point_map_comp]
    have h₃ := hα₂ i j m m' h p.base p.fiber.down.as _ _ rfl rfl h'
    rw [(e.ev Y).map_comp, (e.ev Y).map_comp, NatTrans.comp_app, NatTrans.comp_app,
      e.ev_eqToHom]
    exact comm_aux _ (e.pull_obj m (dobj D i) p.base p.fiber.down.as _ rfl) _ _ _ h₁ _
      (e.pull_obj m' (dobj D j) p.base p.fiber.down.as _ rfl) _ (homMk_id_eq _ h') _ h₃
      (e.pull_obj m' ((K.map (f j).op).toFunctor.obj x) p.base p.fiber.down.as _ rfl)
      (e.pull_obj (f j) x p.base _ _ rfl)
      (congrArg (fun s => ((e.ev Y).obj s).obj p) k) _ h₂
  exact ⟨x, ⟨Pseudofunctor.DescentData.isoMk (fun i => @asIso (K.obj (op (y i))) _ _ _ (φ i) (hi i)) (by
    intro Y q i j m m' h₁ h₂
    subst h₁
    exact hc m m' h₂.symm)⟩⟩

include e in
/-- Descent for functors on points, full part. -/
theorem full_toDescentData (hQ : JointPoints Q)
    (hL : SectionFactorization L) (hs : ∀ c : B, ∃ V : C, c = L.obj (op V))
    (hd : ∀ (V : C) (q : (Q.obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp P).toDescentData
        (fun i : (pointSieve Q f L q).arrows.category => i.obj.hom)).IsEquivalence) :
    ((strictPseudofunctor K).toDescentData f).Full := by
  refine ⟨fun {x x'} a => ?_⟩
  let a₀ : ∀ i, (K.map (f i).op).toFunctor.obj x ⟶ (K.map (f i).op).toFunctor.obj x' :=
    fun i => a.hom i
  obtain ⟨α, hα, hα'⟩ := exists_natTrans_of_local (f := f) L hQ hL hs hd (e.over U x) (e.over U x')
    (fun i c q => eqToHom (e.pull_obj (f i) x c q _ rfl).symm ≫
      ((e.ev (y i)).map (a₀ i)).app (PointLabels.mk c q) ≫ eqToHom (e.pull_obj (f i) x' c q _ rfl))
    (fun i c q => ((Lies.eqToHom _ _ (Functor.congr_obj (e.over (y i) _) (PointLabels.mk c q))).comp
      ((e.lies (y i) (a₀ i) (PointLabels.mk c q)).comp (Lies.eqToHom _ _ _))).of_eq
        ((Category.id_comp _).trans (Category.id_comp _)))
    (fun i {c c'} β q q' h h' => (map_trans_aux _ _ _ _ _ _
      (e.pull_arrow (f i) x' β q q' h _ _ h' rfl rfl) _ _ _
      (e.pull_arrow (f i) x β q q' h _ _ h' rfl rfl) _
      (((e.ev _).map (a₀ i)).naturality (PointLabels.homMk β h))).symm)
    (by
      intro Y i j m m' h c p q q' h₁ h₂ h'
      obtain ⟨k, hk⟩ := ofObj_hom (K := K) x m m' h
      obtain ⟨k', hk'⟩ := ofObj_hom (K := K) x' m m' h
      have hc : (K.map m.op).toFunctor.map (a₀ i) ≫ eqToHom k' =
          eqToHom k ≫ (K.map m'.op).toFunctor.map (a₀ j) := by
        rw [← hk, ← hk']
        exact a.comm (m ≫ f i) m m' rfl h.symm
      have hc' := congrArg (fun s => ((e.ev Y).map s).app (PointLabels.mk c p)) hc
      simp only [(e.ev Y).map_comp, NatTrans.comp_app, e.ev_eqToHom] at hc'
      exact full_aux _ _ _ _ (e.pull_obj m ((K.map (f i).op).toFunctor.obj x) c p q h₁)
        (e.pull_obj m ((K.map (f i).op).toFunctor.obj x') c p q h₁)
        (e.pull_obj m' ((K.map (f j).op).toFunctor.obj x) c p q' h₂)
        (e.pull_obj m' ((K.map (f j).op).toFunctor.obj x') c p q' h₂) (e.pull_map m (a₀ i) c p q h₁) (e.pull_map m' (a₀ j) c p q' h₂)
        (congrArg (fun s => ((e.ev Y).obj s).obj (PointLabels.mk c p)) k')
        (congrArg (fun s => ((e.ev Y).obj s).obj (PointLabels.mk c p)) k)
        hc' _ _ _ _ (((e.ev U).obj x).map (PointLabels.homMk (𝟙 c) h'))
        (((e.ev U).obj x').map (PointLabels.homMk (𝟙 c) h')) (homMk_id_eq _ h') (homMk_id_eq _ h'))
  obtain ⟨φ, rfl⟩ := e.full U α hα
  refine ⟨φ, Pseudofunctor.DescentData.hom_ext fun i => ?_⟩
  have := e.faithful (y i)
  refine (e.ev (y i)).map_injective (NatTrans.ext (funext fun p => ?_))
  refine (e.pull_map (f i) φ p.base p.fiber.down.as _ rfl).trans ?_
  rw [hα']
  exact Stacks.CategoryTheory.Functor.eqToHom_conj_eqToHom_conj _ _ _

end PointEvaluation

end HodgeAtoms.Stack
