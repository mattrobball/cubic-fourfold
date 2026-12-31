module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_label_extension
public import HodgeAtoms.Nodes.«def».stack_layer.point_descent_glue
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import Mathlib.CategoryTheory.Grothendieck

public section

open CategoryTheory Opposite Bicategory

universe w w' z v u v' u' v₁ u₁ t

namespace HodgeAtoms.Stack

open SieveDescent

variable {B : Type u} [Category.{v} B]

/-- The category of points of a set-valued functor. -/
abbrev PointLabels (F : B ⥤ Type w) := Grothendieck (F ⋙ discreteCat.{w, w})

/-- A point as a label. -/
abbrev PointLabels.mk {F : B ⥤ Type w} (c : B) (q : F.obj c) : PointLabels F := ⟨c, ⟨⟨q⟩⟩⟩

/-- The arrow of labels over a restriction. -/
def PointLabels.homMk {F : B ⥤ Type w} {c c' : B} (β : c ⟶ c') {q : F.obj c} {q' : F.obj c'}
    (h : F.map β q = q') : PointLabels.mk c q ⟶ PointLabels.mk c' q' :=
  ⟨β, Discrete.eqToHom h⟩

lemma PointLabels.homMk_base {F : B ⥤ Type w} {c c' : B} (β : c ⟶ c') {q : F.obj c}
    {q' : F.obj c'} (h : F.map β q = q') : (PointLabels.homMk β h).base = β := by rfl

lemma PointLabels.map_eq {F : B ⥤ Type w} {a a' : PointLabels F} (g : a ⟶ a') :
    F.map g.base a.fiber.down.as = a'.fiber.down.as :=
  Discrete.eq_of_hom g.fiber

lemma PointLabels.hom_ext {F : B ⥤ Type w} {a a' : PointLabels F} (g g' : a ⟶ a')
    (h : g.base = g'.base) : g = g' :=
  Grothendieck.ext g g' h Discrete.hom_eq

variable {T : Type u₁} [Category.{v₁} T] {Q : T ⥤ B ⥤ Type w} {U : T} {I : Type t} {y : I → T}
  (f : ∀ i, y i ⟶ U)

variable (Q y) in
/-- A point of some member of a family. -/
structure LocalPoint where
  /-- The member. -/
  i : I
  /-- The base of the point. -/
  c : B
  /-- The point. -/
  q : (Q.obj (y i)).obj c

/-- The image of a point of a member. -/
abbrev LocalPoint.image (p : LocalPoint Q y) : PointLabels (Q.obj U) :=
  PointLabels.mk p.c ((Q.map (f p.i)).app p.c p.q)

variable {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ B)

variable (Q) in
/-- The restrictions of a point which come from a member of the family. -/
def pointSieve {V : C} (q : (Q.obj U).obj (L.obj (op V))) : Sieve V where
  arrows Z z := ∃ (i : I) (x : (Q.obj (y i)).obj (L.obj (op Z))),
    (Q.map (f i)).app _ x = (Q.obj U).map (L.map z.op) q
  downward_closed := by
    rintro Z Z' z ⟨i, x, hx⟩ k
    refine ⟨i, (Q.obj (y i)).map (L.map k.op) x, ?_⟩
    rw [point_naturality, hx, ← point_restrict_comp, ← L.map_comp, ← op_comp]

lemma pointSieve_apply {V : C} (q : (Q.obj U).obj (L.obj (op V))) {Z : C} (z : Z ⟶ V) :
    pointSieve Q f L q z ↔ ∃ (i : I) (x : (Q.obj (y i)).obj (L.obj (op Z))),
      (Q.map (f i)).app _ x = (Q.obj U).map (L.map z.op) q := Iff.of_eq (by rfl)

/-- Every arrow out of a section object is a restriction followed by an isomorphism, and this
factorization is the finest one. -/
def SectionFactorization : Prop :=
  ∀ (V : C) (c : B) (β : L.obj (op V) ⟶ c), ∃ (Z : C) (z : Z ⟶ V) (γ : L.obj (op Z) ⟶ c),
    β = L.map z.op ≫ γ ∧ IsIso γ ∧ ∀ {Z' : C} (z' : Z' ⟶ V) (γ' : L.obj (op Z') ⟶ c),
      β = L.map z'.op ≫ γ' → ∃ k : Z ⟶ Z', k ≫ z' = z ∧ γ' = L.map k.op ≫ γ

/-- The defining property of section factorizations. -/
lemma sectionFactorization_iff : SectionFactorization L ↔
    ∀ (V : C) (c : B) (β : L.obj (op V) ⟶ c), ∃ (Z : C) (z : Z ⟶ V) (γ : L.obj (op Z) ⟶ c),
      β = L.map z.op ≫ γ ∧ IsIso γ ∧ ∀ {Z' : C} (z' : Z' ⟶ V) (γ' : L.obj (op Z') ⟶ c),
        β = L.map z'.op ≫ γ' → ∃ k : Z ⟶ Z', k ≫ z' = z ∧ γ' = L.map k.op ≫ γ :=
  Iff.of_eq (by rfl)

private lemma eqToHom_symm_comp {a b c : B} (h : a = b) (g : b ⟶ c) (g' : a ⟶ c)
    (e : g' = eqToHom h ≫ g) : eqToHom h.symm ≫ g' = g := by
  subst h e
  simp only [eqToHom_refl, Category.id_comp]

variable (P : LocallyDiscrete B ⥤ᵖ Cat.{w', z})

/-- The points of a member family cover the points of the target. -/
theorem nonempty_labelCover (hL : SectionFactorization L) (hs : ∀ c : B, ∃ V : C, c = L.obj (op V))
    (hd : ∀ (V : C) (q : (Q.obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp P).toDescentData
        (fun i : (pointSieve Q f L q).arrows.category => i.obj.hom)).IsEquivalence) :
    Nonempty (LabelCover L P (Grothendieck.forget (Q.obj U ⋙ discreteCat.{w, w}))
      (inducedFunctor (LocalPoint.image f : LocalPoint Q y → PointLabels (Q.obj U)))) := by
  choose V hV using hs
  let pt : ∀ p : PointLabels (Q.obj U), (Q.obj U).obj (L.obj (op (V p.base))) := fun p =>
    (Q.obj U).map (eqToHom (hV p.base)) p.fiber.down.as
  let S : ∀ p : PointLabels (Q.obj U), Sieve (V p.base) := fun p => pointSieve Q f L (pt p)
  choose i x hx using fun (p : PointLabels (Q.obj U)) {Z : C} (z : Z ⟶ V p.base) (hz : S p z) => hz
  have ha : ∀ (p : PointLabels (Q.obj U)) {Z : C} (z : Z ⟶ V p.base) (hz : S p z),
      (Q.obj U).map (eqToHom (hV p.base) ≫ L.map z.op) p.fiber.down.as =
        (Q.map (f (i p z hz))).app _ (x p z hz) := by
    intro p Z z hz
    rw [hx p z hz, point_restrict_comp]
  refine ⟨{
    V := fun p => V p.base
    base_eq := fun p => hV p.base
    S := S
    descent := fun p => hd _ _
    res := fun p {Z} z hz => (⟨i p z hz, L.obj (op Z), x p z hz⟩ : LocalPoint Q y)
    res_eq := fun p {Z} z hz => rfl
    arr := fun p {Z} z hz => ⟨eqToHom (hV p.base) ≫ L.map z.op, Discrete.eqToHom (ha p z hz)⟩
    arr_base := fun p {Z} z hz => Category.comp_id _
    ext := fun g g' h => PointLabels.hom_ext g g' h
    lift := ?_
    factor := ?_ }⟩
  · intro p q q' g g' β h
    have h' : g.base ≫ β = g'.base := h
    refine ⟨⟨β, Discrete.eqToHom ?_⟩, rfl⟩
    exact (congrArg ((Q.obj U).map β) (PointLabels.map_eq g)).symm.trans
      ((point_restrict_comp g.base β p.fiber.down.as).symm.trans
        ((congrArg (fun s => (Q.obj U).map s p.fiber.down.as) h').trans (PointLabels.map_eq g')))
  · intro p q r
    obtain ⟨Z, z, γ, h₁, hγ, h₂⟩ := hL (V p.base) q.c (eqToHom (hV p.base).symm ≫ r.base)
    have h₁' : r.base = eqToHom (hV p.base) ≫ L.map z.op ≫ γ := by
      rw [← h₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hq : (Q.obj U).map r.base p.fiber.down.as = (Q.map (f q.i)).app q.c q.q :=
      PointLabels.map_eq r
    refine ⟨Z, z, ⟨q.i, (Q.obj (y q.i)).map (inv γ) q.q, ?_⟩, γ, h₁', ?_⟩
    · rw [point_naturality, ← hq, ← point_restrict_comp, h₁']
      change _ = (Q.obj U).map (L.map z.op) ((Q.obj U).map (eqToHom (hV p.base)) p.fiber.down.as)
      rw [← point_restrict_comp]
      congr 2
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · intro Z' z' γ' h
      have h' : r.base = eqToHom (hV p.base) ≫ L.map z'.op ≫ γ' := h
      exact h₂ z' γ' (eqToHom_symm_comp _ _ _ h')

variable {P}

/-- Descent data on points with values in a total category, lying over the points. -/
structure PointDescent.IsOver (D : PointDescent Q f (Pseudofunctor.Grothendieck P)) : Prop where
  base_eq : ∀ (i : I) (c : B) (q : (Q.obj (y i)).obj c), (D.obj i c q).base = c
  map : ∀ (i : I) {c c' : B} (β : c ⟶ c') (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y i)).obj c')
    (h : (Q.obj (y i)).map β q = q'),
    Lies (D.map i β q q' h) (base_eq i c q) (base_eq i c' q') β
  trans : ∀ {Y : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j) (c : B)
    (x : (Q.obj Y).obj c) (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c)
    (h₁ : (Q.map m).app c x = q) (h₂ : (Q.map m').app c x = q'),
    Lies (D.trans i j m m' h c x q q' h₁ h₂) (base_eq i c q) (base_eq j c q') (𝟙 c)

variable {f}

/-- The functor on local points given by descent data on points. -/
private noncomputable def localFunctor (hQ : JointPoints Q)
    (D : PointDescent Q f (Pseudofunctor.Grothendieck P)) :
    InducedCategory (PointLabels (Q.obj U)) (LocalPoint.image f : LocalPoint Q y → _) ⥤
      Pseudofunctor.Grothendieck P where
  obj p := D.obj p.i p.c p.q
  map {p p'} g := D.arrow hQ p.i p'.i g.hom.base p.q p'.q (PointLabels.map_eq g.hom)
  map_id p := (D.arrow_self hQ p.i (𝟙 _) p.q p.q (point_restrict_id p.q) _).trans (D.map_id _ _ _)
  map_comp {p p' p''} g g' := (D.arrow_comp hQ p.i p'.i p''.i g.hom.base g'.hom.base p.q p'.q p''.q
    _ _ _).symm

private lemma glue_lies (hQ : JointPoints Q) {D : PointDescent Q f (Pseudofunctor.Grothendieck P)}
    (hD : D.IsOver f) (i j : I) (c : B) (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c)
    (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q') :
    Lies (D.glue hQ i j c q q' h) (hD.base_eq i c q) (hD.base_eq j c q') (𝟙 c) := by
  obtain ⟨Y, n, n', x, hn, hx, hx', -⟩ := (jointPoints_iff Q).1 hQ (f i) (f j) c q q' h
  rw [← D.trans_eq_glue hQ i j c q q' h n n' hn x hx hx']
  exact hD.trans i j n n' hn c x q q' hx hx'

private lemma localFunctor_forget (hQ : JointPoints Q)
    {D : PointDescent Q f (Pseudofunctor.Grothendieck P)} (hD : D.IsOver f) :
    localFunctor hQ D ⋙ Pseudofunctor.Grothendieck.forget P =
      inducedFunctor _ ⋙ Grothendieck.forget (Q.obj U ⋙ discreteCat.{w, w}) := by
  refine CategoryTheory.Functor.ext (fun p => hD.base_eq p.i p.c p.q) fun p p' g => ?_
  have h : Lies ((localFunctor hQ D).map g) (hD.base_eq p.i p.c p.q) (hD.base_eq p'.i p'.c p'.q)
      g.hom.base := by
    have e := (point_naturality (f p.i) g.hom.base p.q).trans (PointLabels.map_eq g.hom)
    change Lies (D.arrow hQ p.i p'.i g.hom.base p.q p'.q _) _ _ _
    rw [D.arrow_eq hQ p.i p'.i g.hom.base p.q p'.q _ _ rfl e]
    exact ((hD.map p.i g.hom.base p.q _ rfl).comp (glue_lies hQ hD p.i p'.i p'.c _ p'.q e)).of_eq
      (Category.comp_id _)
  exact eq_of_lies h

variable [∀ b, IsGroupoid (P.obj b)]

/-- **Descent data on points glue to a functor on all points.** -/
@[blueprint "point_descent_functor_glue"]
theorem PointDescent.exists_functor (hQ : JointPoints Q) (hL : SectionFactorization L)
    (hs : ∀ c : B, ∃ V : C, c = L.obj (op V))
    (hd : ∀ (V : C) (q : (Q.obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp P).toDescentData
        (fun i : (pointSieve Q f L q).arrows.category => i.obj.hom)).IsEquivalence)
    (D : PointDescent Q f (Pseudofunctor.Grothendieck P)) (hD : D.IsOver f) :
    ∃ (N : PointLabels (Q.obj U) ⥤ Pseudofunctor.Grothendieck P)
      (hN : N ⋙ Pseudofunctor.Grothendieck.forget P =
        Grothendieck.forget (Q.obj U ⋙ discreteCat.{w, w}))
      (α : ∀ (i : I) (c : B) (q : (Q.obj (y i)).obj c),
        N.obj (PointLabels.mk c ((Q.map (f i)).app c q)) ⟶ D.obj i c q),
      (∀ i c q, Lies (α i c q) (Functor.congr_obj hN _) (hD.base_eq i c q) (𝟙 c)) ∧
      (∀ (i : I) {c c' : B} (β : c ⟶ c') (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y i)).obj c')
        (h : (Q.obj (y i)).map β q = q')
        (h' : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f i)).app c' q'),
        N.map (PointLabels.homMk β h') ≫ α i c' q' = α i c q ≫ D.map i β q q' h) ∧
      ∀ {Y : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j) (c : B)
        (x : (Q.obj Y).obj c) (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c)
        (h₁ : (Q.map m).app c x = q) (h₂ : (Q.map m').app c x = q')
        (h' : (Q.obj U).map (𝟙 c) ((Q.map (f i)).app c q) = (Q.map (f j)).app c q'),
        N.map (PointLabels.homMk (𝟙 c) h') ≫ α j c q' =
          α i c q ≫ D.trans i j m m' h c x q q' h₁ h₂ := by
  obtain ⟨K⟩ := nonempty_labelCover f L P hL hs hd
  obtain ⟨N, hN, α, hα⟩ := K.exists_extension (localFunctor_forget hQ hD)
  let p : ∀ (i : I) (c : B), (Q.obj (y i)).obj c →
      InducedCategory (PointLabels (Q.obj U)) (LocalPoint.image f : LocalPoint Q y → _) :=
    fun i c q => (⟨i, c, q⟩ : LocalPoint Q y)
  refine ⟨N, hN, fun i c q => α.app (p i c q), fun i c q => hα _, ?_, ?_⟩
  · intro i c c' β q q' h h'
    refine (α.naturality (InducedCategory.homMk (PointLabels.homMk β h') :
      p i c q ⟶ p i c' q')).trans (congrArg (α.app (p i c q) ≫ ·) ?_)
    exact D.arrow_self hQ i β q q' h h'
  · intro Y i j m m' h c x q q' h₁ h₂ h'
    refine (α.naturality (InducedCategory.homMk (PointLabels.homMk (𝟙 c) h') :
      p i c q ⟶ p j c q')).trans (congrArg (α.app (p i c q) ≫ ·) ?_)
    have e : (Q.map (f i)).app c q = (Q.map (f j)).app c q' := (point_restrict_id _).symm.trans h'
    refine (D.arrow_eq hQ i j (𝟙 c) q q' h' q (point_restrict_id q) e).trans ?_
    rw [D.map_id, Category.id_comp]
    exact (D.trans_eq_glue hQ i j c q q' e m m' h x h₁ h₂).symm

/-- **Compatible vertical transformations on the points of the members glue.** -/
@[blueprint "point_descent_transformation_glue"]
theorem exists_natTrans_of_local (hQ : JointPoints Q) (hL : SectionFactorization L)
    (hs : ∀ c : B, ∃ V : C, c = L.obj (op V))
    (hd : ∀ (V : C) (q : (Q.obj U).obj (L.obj (op V))),
      ((L.toPseudofunctor.comp P).toDescentData
        (fun i : (pointSieve Q f L q).arrows.category => i.obj.hom)).IsEquivalence)
    {M N : PointLabels (Q.obj U) ⥤ Pseudofunctor.Grothendieck P}
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget P =
      Grothendieck.forget (Q.obj U ⋙ discreteCat.{w, w}))
    (hN : N ⋙ Pseudofunctor.Grothendieck.forget P =
      Grothendieck.forget (Q.obj U ⋙ discreteCat.{w, w}))
    (a : ∀ (i : I) (c : B) (q : (Q.obj (y i)).obj c),
      M.obj (PointLabels.mk c ((Q.map (f i)).app c q)) ⟶
        N.obj (PointLabels.mk c ((Q.map (f i)).app c q)))
    (ha : ∀ i c q, Lies (a i c q) (Functor.congr_obj hM _) (Functor.congr_obj hN _) (𝟙 c))
    (ha₁ : ∀ (i : I) {c c' : B} (β : c ⟶ c') (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y i)).obj c')
      (_ : (Q.obj (y i)).map β q = q')
      (h' : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f i)).app c' q'),
      M.map (PointLabels.homMk β h') ≫ a i c' q' = a i c q ≫ N.map (PointLabels.homMk β h'))
    (ha₂ : ∀ {Y : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j) (_ : m ≫ f i = m' ≫ f j) (c : B)
      (x : (Q.obj Y).obj c) (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c)
      (_ : (Q.map m).app c x = q) (_ : (Q.map m').app c x = q')
      (h' : (Q.obj U).map (𝟙 c) ((Q.map (f i)).app c q) = (Q.map (f j)).app c q'),
      M.map (PointLabels.homMk (𝟙 c) h') ≫ a j c q' =
        a i c q ≫ N.map (PointLabels.homMk (𝟙 c) h')) :
    ∃ α : M ⟶ N, (∀ p, Lies (α.app p) (Functor.congr_obj hM p) (Functor.congr_obj hN p) (𝟙 _)) ∧
      ∀ i c q, α.app (PointLabels.mk c ((Q.map (f i)).app c q)) = a i c q := by
  obtain ⟨K⟩ := nonempty_labelCover f L P hL hs hd
  let J := inducedFunctor (LocalPoint.image f : LocalPoint Q y → PointLabels (Q.obj U))
  let a' : J ⋙ M ⟶ J ⋙ N :=
    { app := fun p => a p.i p.c p.q
      naturality := by
        intro p p' g
        have hg := PointLabels.map_eq g.hom
        have e : (Q.map (f p.i)).app p'.c ((Q.obj (y p.i)).map g.hom.base p.q) =
            (Q.map (f p'.i)).app p'.c p'.q := (point_naturality (f p.i) g.hom.base p.q).trans hg
        obtain ⟨Y, n, n', x, hn, hx, hx', -⟩ := (jointPoints_iff Q).1 hQ (f p.i) (f p'.i) p'.c _ _ e
        have h₁ := ha₁ p.i g.hom.base p.q _ rfl (point_naturality (f p.i) g.hom.base p.q).symm
        have h₂ := ha₂ p.i p'.i n n' hn p'.c x _ _ hx hx' ((point_restrict_id _).trans e)
        have hg' : g.hom = PointLabels.homMk g.hom.base
              (point_naturality (f p.i) g.hom.base p.q).symm ≫
            PointLabels.homMk (𝟙 p'.c) ((point_restrict_id _).trans e) :=
          PointLabels.hom_ext _ _ (Category.comp_id _).symm
        change M.map g.hom ≫ a p'.i p'.c p'.q = a p.i p.c p.q ≫ N.map g.hom
        rw [hg', M.map_comp, N.map_comp, Category.assoc]
        refine (congrArg (M.map _ ≫ ·) h₂).trans ?_
        rw [← Category.assoc, h₁, Category.assoc] }
  obtain ⟨α, h, h'⟩ := K.exists_natTrans_extension hM hN a' (fun p => ha p.i p.c p.q)
  exact ⟨α, h, fun i c q => h' (⟨i, c, q⟩ : LocalPoint Q y)⟩

end HodgeAtoms.Stack
