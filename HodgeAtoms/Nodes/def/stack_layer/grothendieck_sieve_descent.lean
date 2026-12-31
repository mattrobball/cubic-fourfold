module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical.api

public section

open CategoryTheory Opposite Bicategory

universe w z v u v' u'

namespace HodgeAtoms.Stack.SieveDescent

variable {B : Type u} [Category.{v} B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}

/-- The fibre part of an arrow whose base is a given arrow. -/
private def fib {x y : Pseudofunctor.Grothendieck P} {t : x.base ⟶ y.base} (f : x ⟶ y)
    (h : f.base = t) : (P.map t.toLoc).toFunctor.obj x.fiber ⟶ y.fiber :=
  eqToHom (by rw [h]) ≫ f.fiber

private lemma fib_injective {x y : Pseudofunctor.Grothendieck P} {t : x.base ⟶ y.base}
    {f g : x ⟶ y} (h : f.base = t) (h' : g.base = t) (e : fib f h = fib g h') : f = g := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, γ⟩
  dsimp only at h h'
  subst h
  subst h'
  simp only [fib, eqToHom_refl, Category.id_comp] at e
  rw [e]

variable {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ B)

private lemma mapComp'_comp_app {X Y Z : C} (a : Y ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ X) (h : b ≫ a = c)
    (x : P.obj ⟨L.obj (op X)⟩) :
    ((L.toPseudofunctor.comp P).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x =
      eqToHom ((congrArg (fun t : op X ⟶ op Z => (P.map (L.map t).toLoc).toFunctor.obj x)
          (congrArg Quiver.Hom.op h.symm)).trans
        (congrArg (fun t => (P.map t.toLoc).toFunctor.obj x) (L.map_comp a.op b.op))) ≫
        (P.mapComp (L.map a.op).toLoc (L.map b.op).toLoc).hom.toNatTrans.app x := by
  subst h
  have h₁ : (L.toPseudofunctor.comp P).mapComp' a.op.toLoc b.op.toLoc (b ≫ a).op.toLoc rfl =
      (L.toPseudofunctor.comp P).mapComp a.op.toLoc b.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [h₁]
  have h₂ : P.map₂ (L.toPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom =
      eqToHom (congrArg (fun t => P.map t.toLoc) (L.map_comp a.op b.op)) := by
    have h₀ : (L.toPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom =
        eqToHom (congrArg Quiver.Hom.toLoc (L.map_comp a.op b.op)) := rfl
    exact (congrArg (fun t => P.map₂ t) h₀).trans
      (P.map₂_eqToHom _ _ (congrArg Quiver.Hom.toLoc (L.map_comp a.op b.op)))
  change (P.map₂ (L.toPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom ≫ _).toNatTrans.app x = _
  have h₃ : (P.map₂ (L.toPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom).toNatTrans.app x =
      eqToHom (congrArg (fun T => T.toFunctor.obj x)
        (congrArg (fun t => P.map t.toLoc) (L.map_comp a.op b.op))) := by
    rw [h₂]
    exact Cat.eqToHom_app _ _ _ x
  exact congrArg (· ≫ (P.mapComp (L.map a.op).toLoc (L.map b.op).toLoc).hom.toNatTrans.app x)
    h₃

private lemma fib_comp {X Y Z : C} {x : P.obj ⟨L.obj (op X)⟩} {y : P.obj ⟨L.obj (op Y)⟩}
    {t : P.obj ⟨L.obj (op Z)⟩}
    (f : (⟨_, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, y⟩)
    (g : (⟨_, y⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, t⟩)
    (a : Y ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ X) (h : b ≫ a = c)
    (hf : f.base = L.map a.op) (hg : g.base = L.map b.op) (hfg : (f ≫ g).base = L.map c.op) :
    fib (f ≫ g) hfg =
      ((L.toPseudofunctor.comp P).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x ≫
      (P.map (L.map b.op).toLoc).toFunctor.map (fib f hf) ≫ fib g hg := by
  rw [mapComp'_comp_app L a b c h x]
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, γ⟩
  dsimp only at hf hg
  subst hf hg
  simp only [fib, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl,
    Category.id_comp]
  exact (Category.assoc _ _ _).symm

private lemma fib_grothendieckVertical {b : B} {x y : P.obj ⟨b⟩} (v : x ⟶ y) :
    fib (grothendieckVertical v) (grothendieckVertical_base v) =
      (P.mapId ⟨b⟩).hom.toNatTrans.app x ≫ v := by
  unfold fib
  rw [grothendieckVertical_fiber, ← Category.assoc, eqToHom_trans]
  exact Category.id_comp _

private lemma vert_comp {b c : B} {x y : P.obj ⟨b⟩} {t : P.obj ⟨c⟩} (v : x ⟶ y)
    (g : (⟨b, y⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨c, t⟩) :
    grothendieckVertical v ≫ g = ⟨g.base, (P.map g.base.toLoc).toFunctor.map v ≫ g.fiber⟩ :=
  grothendieckVertical_comp v g.base g.fiber

private lemma exists_eq_vert {b : B} {x y : P.obj ⟨b⟩}
    (f : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, y⟩) (h : f.base = 𝟙 b) :
    ∃ v : x ⟶ y, f = grothendieckVertical v := by
  refine ⟨(P.mapId ⟨b⟩).inv.toNatTrans.app x ≫ fib f h, ?_⟩
  refine fib_injective h (grothendieckVertical_base _) ?_
  rw [fib_grothendieckVertical]
  have e : (P.mapId ⟨b⟩).hom.toNatTrans.app x ≫ (P.mapId ⟨b⟩).inv.toNatTrans.app x = 𝟙 _ :=
    ((Cat.Hom.toNatIso (P.mapId ⟨b⟩)).app x).hom_inv_id
  refine Eq.symm ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fib f h) e).trans (Category.id_comp _))

private lemma vert_comp_eq_iff {b c : B} {x y : P.obj ⟨b⟩} {t : P.obj ⟨c⟩} (v : x ⟶ y)
    {s : b ⟶ c} (g : (⟨b, y⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨c, t⟩) (hg : g.base = s)
    (f : (⟨b, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨c, t⟩) (hf : f.base = s) :
    grothendieckVertical v ≫ g = f ↔ (P.map s.toLoc).toFunctor.map v ≫ fib g hg = fib f hf := by
  subst hg
  rw [vert_comp]
  constructor
  · rintro rfl
    simp only [fib, eqToHom_refl, Category.id_comp]
  · intro h
    refine fib_injective rfl hf ?_
    refine Eq.trans ?_ h
    simp only [fib, eqToHom_refl, Category.id_comp]

private lemma pullHom_aux {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E} {a₁ a₂ b : D}
    {c₁ c₂ d : E} (m₁ : c₁ ≅ F.obj a₁) (m₂ : c₂ ≅ F.obj a₂) (p₁ : a₁ ≅ b) (p₂ : a₂ ≅ b)
    (g : F.obj b ⟶ d) (r₁ : c₁ ≅ d) (r₂ : c₂ ≅ d) (h₁ : r₁.hom = m₁.hom ≫ F.map p₁.hom ≫ g)
    (h₂ : r₂.hom = m₂.hom ≫ F.map p₂.hom ≫ g) :
    m₁.hom ≫ F.map (p₁.hom ≫ p₂.inv) ≫ m₂.inv = r₁.hom ≫ r₂.inv := by
  rw [Iso.eq_comp_inv, h₁, h₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rw [← F.map_comp_assoc p₂.inv, Iso.inv_hom_id, F.map_id, Category.id_comp]

private lemma glue_aux {E : Type*} [Category* E] {c d t t' n e : E}
    (m₁ : c ≅ d) (m₂ : c ≅ n) (k : d ⟶ t) (k' : n ⟶ t') (p₁ : t ≅ e) (p₂ : t' ≅ e)
    (h : k ≫ p₁.hom ≫ p₂.inv = (m₁.inv ≫ m₂.hom) ≫ k') :
    m₁.hom ≫ k ≫ p₁.hom = m₂.hom ≫ k' ≫ p₂.hom := by
  have h' : k ≫ p₁.hom = m₁.inv ≫ m₂.hom ≫ k' ≫ p₂.hom := by
    have := congrArg (· ≫ p₂.hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  rw [h', Iso.hom_inv_id_assoc]

private lemma lift_aux {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂] [Category* E]
    {F₁ : D₁ ⥤ E} {F₂ : D₂ ⥤ E} {x₁ y₁ e₁ : D₁} {x₂ y₂ e₂ : D₂} {x y e : E}
    (a₁ : x ≅ F₁.obj x₁) (a₂ : x ≅ F₂.obj x₂) (b₁ : y ≅ F₁.obj y₁) (b₂ : y ≅ F₂.obj y₂)
    (ξ₁ : x₁ ⟶ e₁) (ξ₂ : x₂ ⟶ e₂) (μ₁ : y₁ ≅ e₁) (μ₂ : y₂ ≅ e₂) (f₁ : F₁.obj e₁ ⟶ e)
    (f₂ : F₂.obj e₂ ≅ e) (ξ : x ⟶ e) (μ : y ≅ e)
    (h₁ : ξ = a₁.hom ≫ F₁.map ξ₁ ≫ f₁) (h₂ : ξ = a₂.hom ≫ F₂.map ξ₂ ≫ f₂.hom)
    (k₁ : μ.hom = b₁.hom ≫ F₁.map μ₁.hom ≫ f₁) (k₂ : μ.hom = b₂.hom ≫ F₂.map μ₂.hom ≫ f₂.hom) :
    F₁.map (ξ₁ ≫ μ₁.inv) ≫ b₁.inv ≫ b₂.hom = (a₁.inv ≫ a₂.hom) ≫ F₂.map (ξ₂ ≫ μ₂.inv) := by
  have e₂' : b₂.hom = μ.hom ≫ f₂.inv ≫ F₂.map μ₂.inv := by
    rw [k₂]; simp [← F₂.map_comp]
  have e₁' : a₂.hom ≫ F₂.map ξ₂ = ξ ≫ f₂.inv := by rw [h₂]; simp
  rw [e₂', k₁]
  simp only [F₂.map_comp, Category.assoc]
  rw [reassoc_of% e₁', h₁]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F₁.map_comp_assoc μ₁.inv, Iso.inv_hom_id, F₁.map_id, Category.id_comp]

/-- A compatible system of objects on a sieve, in the total category: an object over every member
and an arrow over every restriction, functorially. -/
structure System {V : C} (S : Sieve V) (P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}) where
  /-- The object over a member. -/
  obj : ∀ {Z : C} (z : Z ⟶ V), S z → P.obj ⟨L.obj (op Z)⟩
  /-- The arrow over a restriction. -/
  map : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z'),
    k ≫ z = z' → ((⟨_, obj z hz⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, obj z' hz'⟩)
  map_base : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
    (h : k ≫ z = z'), (map k z hz z' hz' h).base = L.map k.op
  map_id : ∀ {Z : C} (z : Z ⟶ V) (hz : S z) (h : 𝟙 Z ≫ z = z), map (𝟙 Z) z hz z hz h = 𝟙 _
  map_comp : ∀ {Z Z' Z'' : C} (k : Z' ⟶ Z) (k' : Z'' ⟶ Z') (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V)
    (hz' : S z') (z'' : Z'' ⟶ V) (hz'' : S z'') (h : k ≫ z = z') (h' : k' ≫ z' = z'')
    (h'' : (k' ≫ k) ≫ z = z''),
    map k z hz z' hz' h ≫ map k' z' hz' z'' hz'' h' = map (k' ≫ k) z hz z'' hz'' h''

variable {L} {V : C} {S : Sieve V}

namespace System

variable (m : System L S P)

private def φ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
    (h : k ≫ z = z') :
    (P.map (L.map k.op).toLoc).toFunctor.obj (m.obj z hz) ⟶ m.obj z' hz' :=
  fib (m.map k z hz z' hz' h) (m.map_base k z hz z' hz' h)

private lemma φ_comp {Z Z' Z'' : C} (k : Z' ⟶ Z) (k' : Z'' ⟶ Z') (k'' : Z'' ⟶ Z)
    (hk : k' ≫ k = k'') (z : Z ⟶ V) (hz : S z)
    (z' : Z' ⟶ V) (hz' : S z') (z'' : Z'' ⟶ V) (hz'' : S z'') (h : k ≫ z = z')
    (h' : k' ≫ z' = z'') (h'' : k'' ≫ z = z'') :
    m.φ k'' z hz z'' hz'' h'' =
      ((L.toPseudofunctor.comp P).mapComp' k.op.toLoc k'.op.toLoc k''.op.toLoc
        (by rw [← hk]; rfl)).hom.toNatTrans.app (m.obj z hz) ≫
      (P.map (L.map k'.op).toLoc).toFunctor.map (m.φ k z hz z' hz' h) ≫
        m.φ k' z' hz' z'' hz'' h' := by
  subst hk
  have e := m.map_comp k k' z hz z' hz' z'' hz'' h h' h''
  have hb : (m.map k z hz z' hz' h ≫ m.map k' z' hz' z'' hz'' h').base = L.map (k' ≫ k).op :=
    (congrArg Pseudofunctor.Grothendieck.Hom.base e).trans (m.map_base _ _ _ _ _ _)
  refine Eq.trans ?_ (fib_comp L _ _ k k' (k' ≫ k) rfl (m.map_base _ _ _ _ _ _)
    (m.map_base _ _ _ _ _ _) hb)
  unfold φ
  congr 1
  exact e.symm

variable [hP : ∀ b, IsGroupoid (P.obj b)]

private noncomputable def φIso {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V)
    (hz' : S z') (h : k ≫ z = z') :
    (P.map (L.map k.op).toLoc).toFunctor.obj (m.obj z hz) ≅ m.obj z' hz' :=
  asIso (m.φ k z hz z' hz' h)

/-- The descent datum of a compatible system. -/
private noncomputable def descentData :
    (L.toPseudofunctor.comp P).DescentData (fun i : S.arrows.category => i.obj.hom) where
  obj i := m.obj i.obj.hom i.property
  hom Y q i₁ i₂ f₁ f₂ h₁ h₂ :=
    (m.φIso f₁ i₁.obj.hom i₁.property q (h₁ ▸ S.downward_closed i₁.property f₁) h₁).hom ≫
      (m.φIso f₂ i₂.obj.hom i₂.property q (h₁ ▸ S.downward_closed i₁.property f₁) h₂).inv
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ := by
    have hS : S q := h₁ ▸ S.downward_closed i₁.property f₁
    have hS' : S q' := hq ▸ S.downward_closed hS g
    have c₁ := m.φ_comp f₁ g gf₁ hg₁ i₁.obj.hom i₁.property q hS q' hS' h₁ hq
      (by rw [← hg₁, Category.assoc, h₁, hq])
    have c₂ := m.φ_comp f₂ g gf₂ hg₂ i₂.obj.hom i₂.property q hS q' hS' h₂ hq
      (by rw [← hg₂, Category.assoc, h₂, hq])
    exact pullHom_aux (F := (P.map (L.map g.op).toLoc).toFunctor)
      ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
        (by rw [← hg₁]; rfl))).app (m.obj i₁.obj.hom i₁.property))
      ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
        (by rw [← hg₂]; rfl))).app (m.obj i₂.obj.hom i₂.property))
      (m.φIso f₁ i₁.obj.hom i₁.property q hS h₁) (m.φIso f₂ i₂.obj.hom i₂.property q hS h₂)
      (m.φ g q hS q' hS' hq) (m.φIso gf₁ i₁.obj.hom i₁.property q' hS' _)
      (m.φIso gf₂ i₂.obj.hom i₂.property q' hS' _) c₁ c₂
  hom_self Y q i g h := Iso.hom_inv_id _
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃ := by
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))

/-- **Objects glue.** A compatible system on a sieve of effective descent is the system of
restrictions of one object. -/
theorem exists_glue
    [((L.toPseudofunctor.comp P).toDescentData
      (fun i : S.arrows.category => i.obj.hom)).EssSurj] :
    ∃ (n : P.obj ⟨L.obj (op V)⟩)
      (ν : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
        (⟨_, n⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, m.obj z hz⟩),
      (∀ {Z : C} (z : Z ⟶ V) (hz : S z), (ν z hz).base = L.map z.op) ∧
      ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
        (h : k ≫ z = z'), ν z hz ≫ m.map k z hz z' hz' h = ν z' hz' := by
  obtain ⟨n, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (L.toPseudofunctor.comp P).toDescentData
      (fun i : S.arrows.category => i.obj.hom)) m.descentData
  let i₀ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z), S.arrows.category := fun z hz => ⟨Over.mk z, hz⟩
  let ν₀ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (P.map (L.map z.op).toLoc).toFunctor.obj n ⟶ m.obj z hz := fun z hz => e.hom.hom (i₀ z hz)
  let ν : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (⟨_, n⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, m.obj z hz⟩ := fun z hz => ⟨L.map z.op, ν₀ z hz⟩
  have hν : ∀ {Z : C} (z : Z ⟶ V) (hz : S z), fib (ν z hz) (t := L.map z.op) rfl = ν₀ z hz :=
    fun z hz => Category.id_comp _
  refine ⟨n, ν, fun z hz => rfl, ?_⟩
  intro Z Z' k z hz z' hz' h
  have hb : (ν z hz ≫ m.map k z hz z' hz' h).base = L.map z'.op := by
    refine (congrArg (L.map z.op ≫ ·) (m.map_base k z hz z' hz' h)).trans ?_
    rw [← L.map_comp, ← op_comp, h]
  refine fib_injective hb rfl ?_
  have c := e.hom.comm z' (i₁ := i₀ z hz) (i₂ := i₀ z' hz') k (𝟙 Z') h (Category.id_comp _)
  have f₁ := fib_comp L (ν z hz) (m.map k z hz z' hz' h) z k z' h rfl (m.map_base _ _ _ _ _ _) hb
  have hb' : (ν z' hz' ≫ m.map (𝟙 Z') z' hz' z' hz' (Category.id_comp _)).base = L.map z'.op := by
    rw [m.map_id, Category.comp_id]
  have f₂ := fib_comp L (ν z' hz') (m.map (𝟙 Z') z' hz' z' hz' (Category.id_comp _)) z' (𝟙 Z') z'
    (Category.id_comp _) rfl (m.map_base _ _ _ _ _ _) hb'
  have f₃ : fib (ν z' hz' ≫ m.map (𝟙 Z') z' hz' z' hz' (Category.id_comp _)) hb' =
      fib (ν z' hz') (t := L.map z'.op) rfl := by
    congr 1
    rw [m.map_id, Category.comp_id]
  refine f₁.trans (Eq.trans ?_ (f₂.symm.trans f₃))
  rw [hν, hν]
  exact glue_aux
    ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' z.op.toLoc k.op.toLoc z'.op.toLoc
        (by rw [← h]; rfl))).app n)
    ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' z'.op.toLoc (𝟙 Z').op.toLoc z'.op.toLoc
        (congrArg (fun t : Z' ⟶ V => t.op.toLoc) (Category.id_comp z')))).app n)
    _ _ (m.φIso k z hz z' hz' h) (m.φIso (𝟙 Z') z' hz' z' hz' (Category.id_comp _)) c

/-- **Arrows glue.** Into an object with a cone over a compatible system on a sieve of descent for
arrows, an arrow is the same thing as a cone. -/
theorem existsUnique_lift
    [((L.toPseudofunctor.comp P).toDescentData
      (fun i : S.arrows.category => i.obj.hom)).Full]
    [((L.toPseudofunctor.comp P).toDescentData
      (fun i : S.arrows.category => i.obj.hom)).Faithful]
    (x y : P.obj ⟨L.obj (op V)⟩)
    (μ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (⟨_, y⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, m.obj z hz⟩)
    (hμ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z), (μ z hz).base = L.map z.op)
    (hμm : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
      (h : k ≫ z = z'), μ z hz ≫ m.map k z hz z' hz' h = μ z' hz')
    (ξ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (⟨_, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, m.obj z hz⟩)
    (hξ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z), (ξ z hz).base = L.map z.op)
    (hξm : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
      (h : k ≫ z = z'), ξ z hz ≫ m.map k z hz z' hz' h = ξ z' hz') :
    ∃! v : (⟨_, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, y⟩,
      v.base = 𝟙 _ ∧ ∀ {Z : C} (z : Z ⟶ V) (hz : S z), v ≫ μ z hz = ξ z hz := by
  let T := (L.toPseudofunctor.comp P).toDescentData (fun i : S.arrows.category => i.obj.hom)
  let μ₀ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (P.map (L.map z.op).toLoc).toFunctor.obj y ≅ m.obj z hz := fun z hz =>
    asIso (fib (μ z hz) (hμ z hz))
  let ξ₀ : ∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (P.map (L.map z.op).toLoc).toFunctor.obj x ⟶ m.obj z hz := fun z hz => fib (ξ z hz) (hξ z hz)
  have cμ : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
      (h : k ≫ z = z'), (μ₀ z' hz').hom =
        ((L.toPseudofunctor.comp P).mapComp' z.op.toLoc k.op.toLoc z'.op.toLoc
          (by rw [← h]; rfl)).hom.toNatTrans.app y ≫
        (P.map (L.map k.op).toLoc).toFunctor.map (μ₀ z hz).hom ≫ m.φ k z hz z' hz' h := by
    intro Z Z' k z hz z' hz' h
    have hb := (congrArg Pseudofunctor.Grothendieck.Hom.base (hμm k z hz z' hz' h)).trans (hμ _ hz')
    refine Eq.trans ?_ (fib_comp L _ _ z k z' h (hμ z hz) (m.map_base _ _ _ _ _ h) hb)
    change fib (μ z' hz') (hμ z' hz') = _
    congr 1
    exact (hμm k z hz z' hz' h).symm
  have cξ : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ V) (hz : S z) (z' : Z' ⟶ V) (hz' : S z')
      (h : k ≫ z = z'), ξ₀ z' hz' =
        ((L.toPseudofunctor.comp P).mapComp' z.op.toLoc k.op.toLoc z'.op.toLoc
          (by rw [← h]; rfl)).hom.toNatTrans.app x ≫
        (P.map (L.map k.op).toLoc).toFunctor.map (ξ₀ z hz) ≫ m.φ k z hz z' hz' h := by
    intro Z Z' k z hz z' hz' h
    have hb := (congrArg Pseudofunctor.Grothendieck.Hom.base (hξm k z hz z' hz' h)).trans (hξ _ hz')
    refine Eq.trans ?_ (fib_comp L _ _ z k z' h (hξ z hz) (m.map_base _ _ _ _ _ h) hb)
    change fib (ξ z' hz') (hξ z' hz') = _
    congr 1
    exact (hξm k z hz z' hz' h).symm
  let η : T.obj x ⟶ T.obj y :=
    { hom := fun i => ξ₀ i.obj.hom i.property ≫ (μ₀ i.obj.hom i.property).inv
      comm := by
        intro Y q i₁ i₂ f₁ f₂ h₁ h₂
        have hS : S q := h₁ ▸ S.downward_closed i₁.property f₁
        exact lift_aux (F₁ := (P.map (L.map f₁.op).toLoc).toFunctor)
          (F₂ := (P.map (L.map f₂.op).toLoc).toFunctor)
          ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc
            q.op.toLoc (by rw [← h₁]; rfl))).app x)
          ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc
            q.op.toLoc (by rw [← h₂]; rfl))).app x)
          ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc
            q.op.toLoc (by rw [← h₁]; rfl))).app y)
          ((Cat.Hom.toNatIso ((L.toPseudofunctor.comp P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc
            q.op.toLoc (by rw [← h₂]; rfl))).app y)
          (ξ₀ i₁.obj.hom i₁.property) (ξ₀ i₂.obj.hom i₂.property)
          (μ₀ i₁.obj.hom i₁.property) (μ₀ i₂.obj.hom i₂.property)
          (m.φ f₁ i₁.obj.hom i₁.property q hS h₁) (m.φIso f₂ i₂.obj.hom i₂.property q hS h₂)
          (ξ₀ q hS) (μ₀ q hS)
          (cξ f₁ i₁.obj.hom i₁.property q hS h₁) (cξ f₂ i₂.obj.hom i₂.property q hS h₂)
          (cμ f₁ i₁.obj.hom i₁.property q hS h₁) (cμ f₂ i₂.obj.hom i₂.property q hS h₂) }
  obtain ⟨v, hv⟩ := T.map_surjective η
  have key : ∀ w : x ⟶ y, (∀ {Z : C} (z : Z ⟶ V) (hz : S z),
      (grothendieckVertical w : (⟨_, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨_, y⟩) ≫ μ z hz =
        ξ z hz) ↔
        T.map w = η := by
    intro w
    constructor
    · intro h
      refine Pseudofunctor.DescentData.hom_ext fun i => ?_
      exact (Iso.eq_comp_inv (μ₀ i.obj.hom i.property)).2
        ((vert_comp_eq_iff w _ (hμ _ _) _ (hξ _ _)).1 (h i.obj.hom i.property))
    · intro h Z z hz
      refine (vert_comp_eq_iff w _ (hμ _ _) _ (hξ _ _)).2 ?_
      exact (Iso.eq_comp_inv (μ₀ z hz)).1
        (congrArg (fun t => Pseudofunctor.DescentData.Hom.hom t (⟨Over.mk z, hz⟩ :
          S.arrows.category)) h)
  refine ⟨grothendieckVertical v, ⟨grothendieckVertical_base v, (key v).2 hv⟩, ?_⟩
  rintro v' ⟨hb, hv'⟩
  obtain ⟨w, rfl⟩ := exists_eq_vert v' hb
  exact congrArg grothendieckVertical (T.map_injective (((key w).1 hv').trans hv.symm))

end System

end HodgeAtoms.Stack.SieveDescent
