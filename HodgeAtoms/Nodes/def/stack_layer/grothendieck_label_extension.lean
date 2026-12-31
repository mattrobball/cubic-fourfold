module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_sieve_descent
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill

public section

open CategoryTheory Opposite Bicategory

universe w z v u v' u' v₁ u₁ v₂ u₂

namespace HodgeAtoms.Stack.SieveDescent

variable {B : Type u} [Category.{v} B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}

/-- An arrow of the total category lies over an arrow of the base, up to equalities of the
end points. -/
def Lies {x y : Pseudofunctor.Grothendieck P} (f : x ⟶ y) {c d : B} (hx : x.base = c)
    (hy : y.base = d) (β : c ⟶ d) : Prop :=
  f.base ≫ eqToHom hy = eqToHom hx ≫ β

lemma lies_iff {x y : Pseudofunctor.Grothendieck P} {f : x ⟶ y} {c d : B} {hx : x.base = c}
    {hy : y.base = d} {β : c ⟶ d} :
    Lies f hx hy β ↔ f.base ≫ eqToHom hy = eqToHom hx ≫ β := Iff.of_eq (by rfl)

lemma Lies.comp {x y t : Pseudofunctor.Grothendieck P} {f : x ⟶ y} {g : y ⟶ t} {c d e : B}
    {hx : x.base = c} {hy : y.base = d} {ht : t.base = e} {β : c ⟶ d} {γ : d ⟶ e}
    (hf : Lies f hx hy β) (hg : Lies g hy ht γ) : Lies (f ≫ g) hx ht (β ≫ γ) := by
  subst hx hy ht
  simp only [Lies, eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg ⊢
  subst hf hg
  rfl

lemma Lies.id (x : Pseudofunctor.Grothendieck P) {c : B} (hx : x.base = c) :
    Lies (𝟙 x) hx hx (𝟙 c) := by
  subst hx
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma Lies.eqToHom {x y : Pseudofunctor.Grothendieck P} (h : x = y) {c : B} (hx : x.base = c)
    (hy : y.base = c) : Lies (eqToHom h) hx hy (𝟙 c) := by
  subst h
  exact Lies.id x hx

lemma Lies.of_eq {x y : Pseudofunctor.Grothendieck P} {f : x ⟶ y} {c d : B} {hx : x.base = c}
    {hy : y.base = d} {β β' : c ⟶ d} (hf : Lies f hx hy β) (h : β = β') : Lies f hx hy β' :=
  h ▸ hf

lemma Lies.map {A : Type*} [Category* A] {b : A ⥤ B} {M : A ⥤ Pseudofunctor.Grothendieck P}
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget P = b) {q q' : A} (κ : q ⟶ q') :
    Lies (M.map κ) (Functor.congr_obj hM q) (Functor.congr_obj hM q') (b.map κ) := by
  subst hM
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma Lies.ext [∀ b, IsGroupoid (P.obj b)] {x y t : Pseudofunctor.Grothendieck P} (f : x ⟶ y)
    {g g' : y ⟶ t} {c d : B} {hy : y.base = c} {ht : t.base = d} {β : c ⟶ d}
    (hg : Lies g hy ht β) (hg' : Lies g' hy ht β) (h : f ≫ g = f ≫ g') : g = g' := by
  subst hy ht
  exact groth_cancel f g g' ((cancel_mono _).1 (hg.trans hg'.symm)) h

private lemma comp_eqToHom_cancel {E : Type*} [Category* E] {a c d e e' : E} (f : a ⟶ c)
    (g : c ⟶ d) (k : d ⟶ e) (h : e = e') :
    (f ≫ g) ≫ k = (f ≫ g ≫ k ≫ eqToHom h) ≫ eqToHom h.symm := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]

private lemma eq_of_comp_eqToHom {E : Type*} [Category* E] {a a' c c' : E} (f : a ⟶ c)
    (g : a' ⟶ c') (h : a = a') (h' : c = c') (e : f ≫ eqToHom h' = eqToHom h ≫ g) :
    f = eqToHom h ≫ g ≫ eqToHom h'.symm := by
  subst h h'
  simpa only [eqToHom_refl, Category.comp_id] using e

lemma eq_of_lies {x y : Pseudofunctor.Grothendieck P} {f : x ⟶ y} {c d : B} {hx : x.base = c}
    {hy : y.base = d} {β : c ⟶ d} (h : Lies f hx hy β) :
    f.base = eqToHom hx ≫ β ≫ eqToHom hy.symm :=
  eq_of_comp_eqToHom _ _ _ _ h

/-- An arrow out of an object factors uniquely through any other arrow out of it, over any
factorization of the base. -/
theorem existsUnique_fill [∀ b, IsGroupoid (P.obj b)] {a x y : Pseudofunctor.Grothendieck P}
    (f : a ⟶ x) (g : a ⟶ y) (β : x.base ⟶ y.base) (h : f.base ≫ β = g.base) :
    ∃! v : x ⟶ y, v.base = β ∧ f ≫ v = g := by
  let x' : Pseudofunctor.Grothendieck P := ⟨y.base, (P.map β.toLoc).toFunctor.obj x.fiber⟩
  let can : x ⟶ x' := ⟨β, 𝟙 _⟩
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := groth_existsUnique_vertical (f ≫ can) g rfl
    ((Category.comp_id _).trans h)
  have hb : (can ≫ v).base = β := (congrArg (β ≫ ·) hv).trans (Category.comp_id _)
  refine ⟨can ≫ v, ⟨hb, (Category.assoc _ _ _).symm.trans hv'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact groth_cancel f _ _ (hw.trans hb.symm)
    (hw'.trans (hv'.symm.trans (Category.assoc _ _ _)))

variable {C : Type u'} [Category.{v'} C]

/-- Labels, local labels, and for every label a sieve of effective descent whose members give
local restrictions of the label. -/
structure LabelCover (L : Cᵒᵖ ⥤ B) (P : LocallyDiscrete B ⥤ᵖ Cat.{w, z})
    {Λ : Type u₁} [Category.{v₁} Λ] (b : Λ ⥤ B) {𝓛 : Type u₂} [Category.{v₂} 𝓛] (J : 𝓛 ⥤ Λ) where
  /-- The test object of a label. -/
  V : Λ → C
  base_eq : ∀ p, b.obj p = L.obj (op (V p))
  /-- The covering sieve of a label. -/
  S : ∀ p, Sieve (V p)
  descent : ∀ p, ((L.toPseudofunctor.comp P).toDescentData
    (fun i : (S p).arrows.category => i.obj.hom)).IsEquivalence
  /-- The restriction of a label to a member of its sieve. -/
  res : ∀ (p : Λ) {Z : C} (z : Z ⟶ V p), S p z → 𝓛
  res_eq : ∀ (p : Λ) {Z : C} (z : Z ⟶ V p) (hz : S p z), b.obj (J.obj (res p z hz)) = L.obj (op Z)
  /-- The restriction arrow. -/
  arr : ∀ (p : Λ) {Z : C} (z : Z ⟶ V p) (hz : S p z), p ⟶ J.obj (res p z hz)
  arr_base : ∀ (p : Λ) {Z : C} (z : Z ⟶ V p) (hz : S p z),
    b.map (arr p z hz) ≫ eqToHom (res_eq p z hz) = eqToHom (base_eq p) ≫ L.map z.op
  ext : ∀ {p q : Λ} (f g : p ⟶ q), b.map f = b.map g → f = g
  lift : ∀ {p q q' : Λ} (c : p ⟶ q) (c' : p ⟶ q') (β : b.obj q ⟶ b.obj q'),
    b.map c ≫ β = b.map c' → ∃ t : q ⟶ q', b.map t = β
  factor : ∀ {p : Λ} {q : 𝓛} (r : p ⟶ J.obj q), ∃ (Z : C) (z : Z ⟶ V p) (_ : S p z)
    (γ : L.obj (op Z) ⟶ b.obj (J.obj q)), b.map r = eqToHom (base_eq p) ≫ L.map z.op ≫ γ ∧
      ∀ {Z' : C} (z' : Z' ⟶ V p) (γ' : L.obj (op Z') ⟶ b.obj (J.obj q)),
        b.map r = eqToHom (base_eq p) ≫ L.map z'.op ≫ γ' →
          ∃ k : Z ⟶ Z', k ≫ z' = z ∧ γ' = L.map k.op ≫ γ

namespace LabelCover

variable {L : Cᵒᵖ ⥤ B} {Λ : Type u₁} [Category.{v₁} Λ] {b : Λ ⥤ B} {𝓛 : Type u₂}
  [Category.{v₂} 𝓛] {J : 𝓛 ⥤ Λ} (K : LabelCover L P b J)

section
variable [J.Full]

private lemma exists_trans (p : Λ) {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z)
    (z' : Z' ⟶ K.V p) (hz' : K.S p z') (h : k ≫ z = z') :
    ∃ t : K.res p z hz ⟶ K.res p z' hz',
      b.map (J.map t) = eqToHom (K.res_eq p z hz) ≫ L.map k.op ≫ eqToHom (K.res_eq p z' hz').symm := by
  obtain ⟨t, ht⟩ := K.lift (K.arr p z hz) (K.arr p z' hz')
    (eqToHom (K.res_eq p z hz) ≫ L.map k.op ≫ eqToHom (K.res_eq p z' hz').symm) (by
      rw [← cancel_mono (eqToHom (K.res_eq p z' hz')), K.arr_base p z' hz']
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, K.arr_base p z hz, Category.assoc, ← L.map_comp, ← op_comp, h])
  exact ⟨J.preimage t, by rw [J.map_preimage, ht]⟩

/-- The arrow between restrictions of a label. -/
private noncomputable def trans (p : Λ) {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z)
    (z' : Z' ⟶ K.V p) (hz' : K.S p z') (h : k ≫ z = z') : K.res p z hz ⟶ K.res p z' hz' :=
  (K.exists_trans p k z hz z' hz' h).choose

private lemma trans_base (p : Λ) {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z)
    (z' : Z' ⟶ K.V p) (hz' : K.S p z') (h : k ≫ z = z') :
    b.map (J.map (K.trans p k z hz z' hz' h)) =
      eqToHom (K.res_eq p z hz) ≫ L.map k.op ≫ eqToHom (K.res_eq p z' hz').symm :=
  (K.exists_trans p k z hz z' hz' h).choose_spec

private lemma arr_trans (p : Λ) {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z)
    (z' : Z' ⟶ K.V p) (hz' : K.S p z') (h : k ≫ z = z') :
    K.arr p z hz ≫ J.map (K.trans p k z hz z' hz' h) = K.arr p z' hz' := by
  apply K.ext
  rw [b.map_comp, K.trans_base, ← cancel_mono (eqToHom (K.res_eq p z' hz')), K.arr_base p z' hz']
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, K.arr_base p z hz, Category.assoc, ← L.map_comp, ← op_comp, h]

variable [J.Faithful]

omit [J.Full] in
include K in
private lemma local_ext {q q' : 𝓛} (f g : q ⟶ q') (h : b.map (J.map f) = b.map (J.map g)) :
    f = g := J.map_injective (K.ext _ _ h)

private lemma trans_id (p : Λ) {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z) (h : 𝟙 Z ≫ z = z) :
    K.trans p (𝟙 Z) z hz z hz h = 𝟙 _ := by
  apply K.local_ext
  rw [K.trans_base, J.map_id, b.map_id, op_id, L.map_id, Category.id_comp, eqToHom_trans]
  rfl

private lemma trans_comp (p : Λ) {Z Z' Z'' : C} (k : Z' ⟶ Z) (k' : Z'' ⟶ Z') (z : Z ⟶ K.V p)
    (hz : K.S p z) (z' : Z' ⟶ K.V p) (hz' : K.S p z') (z'' : Z'' ⟶ K.V p) (hz'' : K.S p z'')
    (h : k ≫ z = z') (h' : k' ≫ z' = z'') (h'' : (k' ≫ k) ≫ z = z'') :
    K.trans p k z hz z' hz' h ≫ K.trans p k' z' hz' z'' hz'' h' =
      K.trans p (k' ≫ k) z hz z'' hz'' h'' := by
  apply K.local_ext
  rw [J.map_comp, b.map_comp, K.trans_base, K.trans_base, K.trans_base, op_comp, L.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- An object of the total category, moved to an equal base. -/
private def tr (x : Pseudofunctor.Grothendieck P) {c : B} (h : x.base = c) : P.obj ⟨c⟩ :=
  h ▸ x.fiber

private lemma tr_eq (x : Pseudofunctor.Grothendieck P) {c : B} (h : x.base = c) :
    x = ⟨c, tr x h⟩ := by
  subst h; rfl

variable {M : 𝓛 ⥤ Pseudofunctor.Grothendieck P}
  (hM : M ⋙ Pseudofunctor.Grothendieck.forget P = J ⋙ b)

omit [J.Full] [J.Faithful] in
include hM in
private lemma sys_base (p : Λ) {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z) :
    (M.obj (K.res p z hz)).base = L.obj (op Z) :=
  (Functor.congr_obj hM _).trans (K.res_eq p z hz)

private lemma lies_strict {x y : Pseudofunctor.Grothendieck P} {f : x ⟶ y} {c d : B}
    {hx : x.base = c} {hy : y.base = d} {β : c ⟶ d} (hf : Lies f hx hy β) {c' d' : B}
    (hc : c = c') (hd : d = d') {β' : c' ⟶ d'} (h : β = eqToHom hc ≫ β' ≫ eqToHom hd.symm) :
    Lies f (hx.trans hc) (hy.trans hd) β' := by
  subst hc hd
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  exact hf

private lemma lies_base {c d : B} {x : P.obj ⟨c⟩} {y : P.obj ⟨d⟩}
    {f : (⟨c, x⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨d, y⟩} {β : c ⟶ d} (hf : Lies f rfl rfl β) :
    f.base = β :=
  (Category.comp_id _).symm.trans (hf.trans (Category.id_comp _))

/-- The system of values of a functor on local labels, over the sieve of a label. -/
private noncomputable def system (p : Λ) : System L (K.S p) P where
  obj z hz := tr (M.obj (K.res p z hz)) (K.sys_base hM p z hz)
  map k z hz z' hz' h := eqToHom (tr_eq _ _).symm ≫ M.map (K.trans p k z hz z' hz' h) ≫
    eqToHom (tr_eq _ _)
  map_base k z hz z' hz' h := by
    apply lies_base
    refine ((Lies.eqToHom _ rfl (K.sys_base hM p z hz)).comp
      ((lies_strict (Lies.map hM (K.trans p k z hz z' hz' h)) (K.res_eq p z hz)
        (K.res_eq p z' hz') (K.trans_base p k z hz z' hz' h)).comp
        (Lies.eqToHom _ (K.sys_base hM p z' hz') rfl))).of_eq ?_
    rw [Category.id_comp, Category.comp_id]
  map_id z hz h := by
    rw [K.trans_id, M.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp k k' z hz z' hz' z'' hz'' h h' h'' := by
    rw [← K.trans_comp p k k' z hz z' hz' z'' hz'' h h' h'', M.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A cone over the values of a functor on the local restrictions of a label. -/
structure Cone (M : 𝓛 ⥤ Pseudofunctor.Grothendieck P)
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget P = J ⋙ b) (p : Λ)
    (x : Pseudofunctor.Grothendieck P) {c : B} (hx : x.base = c) (t : c ⟶ b.obj p) where
  /-- The arrow to the value at a local restriction. -/
  app : ∀ {q : 𝓛} (_ : p ⟶ J.obj q), x ⟶ M.obj q
  lies : ∀ {q : 𝓛} (r : p ⟶ J.obj q), Lies (app r) hx (Functor.congr_obj hM q) (t ≫ b.map r)
  comm : ∀ {q q' : 𝓛} (r : p ⟶ J.obj q) (κ : q ⟶ q'), app r ≫ M.map κ = app (r ≫ J.map κ)

variable [∀ b, IsGroupoid (P.obj b)]

omit [J.Full] [J.Faithful] [∀ b, IsGroupoid (P.obj b)] in
private lemma cone_lies {p : Λ} {x : Pseudofunctor.Grothendieck P} {c : B} {hx : x.base = c}
    {t : c ⟶ b.obj p} (ξ : Cone M hM p x hx t) {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z) :
    Lies (ξ.app (K.arr p z hz) ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz))) hx rfl
      (t ≫ eqToHom (K.base_eq p) ≫ L.map z.op) := by
  have h := lies_strict (ξ.lies (K.arr p z hz)) rfl (K.res_eq p z hz)
    (β' := t ≫ eqToHom (K.base_eq p) ≫ L.map z.op) (by
      rw [eqToHom_refl, Category.id_comp, ← K.arr_base p z hz]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact (h.comp (Lies.eqToHom _ (K.sys_base hM p z hz) rfl)).of_eq (Category.comp_id _)

omit [∀ b, IsGroupoid (P.obj b)] in
private lemma cone_system {p : Λ} {x : Pseudofunctor.Grothendieck P} {c : B} {hx : x.base = c}
    {t : c ⟶ b.obj p} (ξ : Cone M hM p x hx t) {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p)
    (hz : K.S p z) (z' : Z' ⟶ K.V p) (hz' : K.S p z') (h : k ≫ z = z') :
    (ξ.app (K.arr p z hz) ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz))) ≫
        (K.system hM p).map k z hz z' hz' h =
      ξ.app (K.arr p z' hz') ≫ eqToHom (tr_eq _ (K.sys_base hM p z' hz')) := by
  have h₁ := (ξ.comm (K.arr p z hz) (K.trans p k z hz z' hz' h)).trans
    (congrArg ξ.app (K.arr_trans p k z hz z' hz' h))
  rw [← h₁]
  change (_ ≫ eqToHom _) ≫ eqToHom _ ≫ M.map _ ≫ eqToHom _ = _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

omit [∀ b, IsGroupoid (P.obj b)] in
include K in
private lemma exists_fac {p : Λ} {q : 𝓛} (r : p ⟶ J.obj q) :
    ∃ (Z : C) (z : Z ⟶ K.V p) (hz : K.S p z) (κ : K.res p z hz ⟶ q),
      K.arr p z hz ≫ J.map κ = r ∧
      ∀ {Z' : C} (z' : Z' ⟶ K.V p) (hz' : K.S p z') (κ' : K.res p z' hz' ⟶ q),
        K.arr p z' hz' ≫ J.map κ' = r →
          ∃ (k : Z ⟶ Z') (h : k ≫ z' = z), κ' = K.trans p k z' hz' z hz h ≫ κ := by
  obtain ⟨Z, z, hz, γ, h₁, h₂⟩ := K.factor r
  have h₃ : b.map (K.arr p z hz) ≫ eqToHom (K.res_eq p z hz) ≫ γ = b.map r := by
    rw [← Category.assoc, K.arr_base p z hz, Category.assoc, h₁]
  obtain ⟨t, ht⟩ := K.lift (K.arr p z hz) r (eqToHom (K.res_eq p z hz) ≫ γ) h₃
  refine ⟨Z, z, hz, J.preimage t, ?_, ?_⟩
  · rw [J.map_preimage]
    exact K.ext _ _ (by rw [b.map_comp, ht, h₃])
  · intro Z' z' hz' κ' h
    obtain ⟨k, hk, hγ⟩ := h₂ z' (eqToHom (K.res_eq p z' hz').symm ≫ b.map (J.map κ')) (by
      rw [← h, b.map_comp, ← Category.assoc, ← K.arr_base p z' hz']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    refine ⟨k, hk, K.local_ext _ _ ?_⟩
    rw [J.map_comp, b.map_comp, K.trans_base, J.map_preimage, ht]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← hγ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

include K in
/-- Arrows into an object with a cone over the base of a label are cones. -/
theorem existsUnique_of_cone (p : Λ) {y : Pseudofunctor.Grothendieck P} {hy : y.base = b.obj p}
    (ν : Cone M hM p y hy (𝟙 _)) {x : Pseudofunctor.Grothendieck P} {c : B} {hx : x.base = c}
    {t : c ⟶ b.obj p} (ξ : Cone M hM p x hx t) :
    ∃! v : x ⟶ y, Lies v hx hy t ∧ ∀ {q : 𝓛} (r : p ⟶ J.obj q), v ≫ ν.app r = ξ.app r := by
  have := K.descent p
  have e := K.base_eq p
  rcases y with ⟨yb, y⟩
  obtain rfl : yb = L.obj (op (K.V p)) := hy.trans e
  let τ : x.base ⟶ L.obj (op (K.V p)) := eqToHom hx ≫ t ≫ eqToHom e
  let x' : P.obj ⟨L.obj (op (K.V p))⟩ := (P.map τ.toLoc).toFunctor.obj x.fiber
  let can : x ⟶ (⟨_, x'⟩ : Pseudofunctor.Grothendieck P) := ⟨τ, 𝟙 _⟩
  have hμ : ∀ {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z), (ν.app (K.arr p z hz) ≫
      eqToHom (tr_eq _ (K.sys_base hM p z hz))).base = L.map z.op := by
    intro Z z hz
    have h := K.cone_lies hM ν z hz
    refine (Category.comp_id _).symm.trans (h.trans ?_)
    rw [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hξ : ∀ {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z), τ ≫ L.map z.op =
      (ξ.app (K.arr p z hz) ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz))).base := by
    intro Z z hz
    have h := K.cone_lies hM ξ z hz
    refine Eq.trans ?_ (h.symm.trans (Category.comp_id _))
    simp only [τ, Category.assoc]
  choose ξ' hξ' _ using fun {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z) =>
    existsUnique_fill can (ξ.app (K.arr p z hz) ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz)))
      (L.map z.op) (hξ z hz)
  have hξm : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z) (z' : Z' ⟶ K.V p)
      (hz' : K.S p z') (h : k ≫ z = z'),
      ξ' z hz ≫ (K.system hM p).map k z hz z' hz' h = ξ' z' hz' := by
    intro Z Z' k z hz z' hz' h
    refine groth_cancel can _ _ ?_ ?_
    · refine Eq.trans ?_ (hξ' z' hz').1.symm
      refine (congrArg₂ (· ≫ ·) (hξ' z hz).1 ((K.system hM p).map_base k z hz z' hz' h)).trans ?_
      rw [← L.map_comp, ← op_comp, h]
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hξ' z hz).2).trans ?_)
      exact (K.cone_system hM ξ k z hz z' hz' h).trans (hξ' z' hz').2.symm
  obtain ⟨v₀, ⟨hb, hv⟩, hu⟩ := (K.system hM p).existsUnique_lift x' y
    (fun z hz => ν.app (K.arr p z hz) ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz))) hμ
    (K.cone_system hM ν) (fun z hz => ξ' z hz) (fun z hz => (hξ' z hz).1) hξm
  refine ⟨can ≫ v₀, ⟨?_, fun {q} r => ?_⟩, ?_⟩
  · have h : (can ≫ v₀).base = τ := (congrArg (τ ≫ ·) hb).trans (Category.comp_id _)
    refine (congrArg (· ≫ eqToHom hy) h).trans ?_
    simp only [τ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · obtain ⟨Z, z, hz, κ, rfl, -⟩ := K.exists_fac r
    rw [← ν.comm, ← ξ.comm, ← Category.assoc]
    refine congrArg (· ≫ M.map κ) ?_
    refine (cancel_mono (eqToHom (tr_eq _ (K.sys_base hM p z hz)))).1 ?_
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (can ≫ ·) (hv z hz)).trans (hξ' z hz).2
  · rintro w ⟨hw, hw'⟩
    have hwb : τ ≫ 𝟙 _ = w.base := by
      have hw₁ : w.base ≫ eqToHom hy = eqToHom hx ≫ t := hw
      rw [Category.comp_id, ← cancel_mono (eqToHom hy), hw₁]
      simp only [τ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    obtain ⟨w₀, ⟨hw₀, hw₀'⟩, -⟩ := existsUnique_fill can w (𝟙 _) hwb
    rw [← hw₀']
    refine congrArg (can ≫ ·) (hu w₀ ⟨hw₀, fun {Z} z hz => ?_⟩)
    refine groth_cancel can _ _ ?_ ?_
    · refine (congrArg₂ (· ≫ ·) hw₀ (hμ z hz)).trans ?_
      exact (Category.id_comp _).trans (hξ' z hz).1.symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw₀').trans ?_)
      refine Eq.trans ?_ (hξ' z hz).2.symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hw' _))

include K in
/-- The values of a functor on the local restrictions of a label glue. -/
theorem exists_cone (p : Λ) : ∃ (y : Pseudofunctor.Grothendieck P) (hy : y.base = b.obj p),
    Nonempty (Cone M hM p y hy (𝟙 _)) := by
  have := K.descent p
  obtain ⟨n, ν, hν, hνm⟩ := (K.system hM p).exists_glue
  let ν' : ∀ {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z),
      (⟨_, n⟩ : Pseudofunctor.Grothendieck P) ⟶ M.obj (K.res p z hz) := fun z hz =>
    ν z hz ≫ eqToHom (tr_eq _ (K.sys_base hM p z hz)).symm
  have hν' : ∀ {Z Z' : C} (k : Z' ⟶ Z) (z : Z ⟶ K.V p) (hz : K.S p z) (z' : Z' ⟶ K.V p)
      (hz' : K.S p z') (h : k ≫ z = z'),
      ν' z hz ≫ M.map (K.trans p k z hz z' hz' h) = ν' z' hz' := by
    intro Z Z' k z hz z' hz' h
    have h₁ : ν z hz ≫ eqToHom _ ≫ M.map (K.trans p k z hz z' hz' h) ≫ eqToHom _ = ν z' hz' :=
      hνm k z hz z' hz' h
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom (tr_eq _ (K.sys_base hM p z' hz')).symm) h₁)
    exact comp_eqToHom_cancel _ _ _ _
  have hl : ∀ {Z : C} (z : Z ⟶ K.V p) (hz : K.S p z), Lies (ν' z hz) (K.base_eq p).symm
      (Functor.congr_obj hM _) (b.map (K.arr p z hz)) := by
    intro Z z hz
    have h₁ : Lies (ν z hz) rfl rfl (L.map z.op) :=
      (Category.comp_id _).trans ((hν z hz).trans (Category.id_comp _).symm)
    refine lies_strict ((h₁.comp (Lies.eqToHom (tr_eq _ (K.sys_base hM p z hz)).symm rfl
      (K.sys_base hM p z hz))).of_eq (Category.comp_id _)) (K.base_eq p).symm
        (K.res_eq p z hz).symm ?_
    rw [K.arr_base p z hz, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  choose Z z hz κ hκ hmin using fun {q : 𝓛} (r : p ⟶ J.obj q) => K.exists_fac r
  have key : ∀ {q : 𝓛} (r : p ⟶ J.obj q) {Z' : C} (z' : Z' ⟶ K.V p) (hz' : K.S p z')
      (κ' : K.res p z' hz' ⟶ q), K.arr p z' hz' ≫ J.map κ' = r →
      ν' z' hz' ≫ M.map κ' = ν' (z r) (hz r) ≫ M.map (κ r) := by
    intro q r Z' z' hz' κ' h
    obtain ⟨k, hk, e⟩ := hmin r z' hz' κ' h
    rw [e, M.map_comp, ← Category.assoc, hν']
  refine ⟨⟨_, n⟩, (K.base_eq p).symm, ⟨
    { app := fun r => ν' (z r) (hz r) ≫ M.map (κ r)
      lies := fun r => ?_
      comm := fun r κ' => ?_ }⟩⟩
  · refine ((hl (z r) (hz r)).comp (Lies.map hM (κ r))).of_eq ?_
    exact (b.map_comp _ _).symm.trans ((congrArg b.map (hκ r)).trans (Category.id_comp _).symm)
  · rw [Category.assoc, ← M.map_comp]
    refine key _ _ _ _ ?_
    rw [J.map_comp, ← Category.assoc, hκ]

include K in
/-- **Functors extend from local labels.** -/
@[blueprint "grothendieck_label_functor_extension"]
theorem exists_extension : ∃ (N : Λ ⥤ Pseudofunctor.Grothendieck P)
    (hN : N ⋙ Pseudofunctor.Grothendieck.forget P = b) (α : J ⋙ N ⟶ M),
    ∀ q, Lies (α.app q) (Functor.congr_obj hN (J.obj q)) (Functor.congr_obj hM q) (𝟙 _) := by
  choose y hy ν using fun p => K.exists_cone hM p
  let ν : ∀ p, Cone M hM p (y p) (hy p) (𝟙 _) := fun p => (ν p).some
  let ξ : ∀ {p p' : Λ} (s : p ⟶ p'), Cone M hM p' (y p) (hy p) (b.map s) := fun {p p'} s =>
    { app := fun r => (ν p).app (s ≫ r)
      lies := fun r => ((ν p).lies (s ≫ r)).of_eq (by rw [Category.id_comp, b.map_comp])
      comm := fun r κ => ((ν p).comm (s ≫ r) κ).trans (by rw [Category.assoc]) }
  choose N hN hu using fun (p p' : Λ) (s : p ⟶ p') => K.existsUnique_of_cone hM p' (ν p') (ξ s)
  have hN₂ : ∀ {p p' : Λ} (s : p ⟶ p') {q : 𝓛} (r : p' ⟶ J.obj q),
      N p p' s ≫ (ν p').app r = (ν p).app (s ≫ r) := fun s _ r => (hN _ _ s).2 r
  let F : Λ ⥤ Pseudofunctor.Grothendieck P :=
    { obj := y
      map := fun {p p'} s => N p p' s
      map_id := fun p => by
        refine (hu p p (𝟙 p) (𝟙 _) ⟨(Lies.id _ _).of_eq (b.map_id p).symm, fun r => ?_⟩).symm
        rw [Category.id_comp]
        exact congrArg (ν p).app (Category.id_comp r).symm
      map_comp := fun {p p' p''} s s' => by
        refine (hu p p'' (s ≫ s') (N p p' s ≫ N p' p'' s')
          ⟨((hN _ _ s).1.comp (hN _ _ s').1).of_eq (b.map_comp s s').symm, fun r => ?_⟩).symm
        rw [Category.assoc, hN₂, hN₂]
        exact congrArg (ν p).app (Category.assoc s s' r).symm }
  have hF : F ⋙ Pseudofunctor.Grothendieck.forget P = b := by
    refine CategoryTheory.Functor.ext hy fun p p' s => ?_
    have h : (N p p' s).base ≫ eqToHom (hy p') = eqToHom (hy p) ≫ b.map s := (hN _ _ s).1
    change (N p p' s).base = _
    exact eq_of_comp_eqToHom _ _ _ _ h
  refine ⟨F, hF, { app := fun q => (ν (J.obj q)).app (𝟙 _), naturality := fun q q' κ => ?_ }, ?_⟩
  · refine (hN₂ (J.map κ) (𝟙 _)).trans (Eq.trans ?_ ((ν (J.obj q)).comm (𝟙 _) κ).symm)
    exact congrArg (ν (J.obj q)).app ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro q
    exact ((ν (J.obj q)).lies (𝟙 _)).of_eq (by rw [b.map_id, Category.id_comp])

include K in
/-- **Vertical transformations extend from local labels.** -/
@[blueprint "grothendieck_label_transformation_extension"]
theorem exists_natTrans_extension {M N : Λ ⥤ Pseudofunctor.Grothendieck P}
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget P = b)
    (hN : N ⋙ Pseudofunctor.Grothendieck.forget P = b) (a : J ⋙ M ⟶ J ⋙ N)
    (ha : ∀ q, Lies (a.app q) (Functor.congr_obj hM (J.obj q)) (Functor.congr_obj hN (J.obj q))
      (𝟙 _)) :
    ∃ α : M ⟶ N, (∀ p, Lies (α.app p) (Functor.congr_obj hM p) (Functor.congr_obj hN p) (𝟙 _)) ∧
      ∀ q, α.app (J.obj q) = a.app q := by
  have hN' : (J ⋙ N) ⋙ Pseudofunctor.Grothendieck.forget P = J ⋙ b :=
    congrArg (J ⋙ ·) hN
  let ν : ∀ p, Cone (J ⋙ N) hN' p (N.obj p) (Functor.congr_obj hN p) (𝟙 _) := fun p =>
    { app := fun r => N.map r
      lies := fun r => (Lies.map hN r).of_eq (Category.id_comp _).symm
      comm := fun r κ => (N.map_comp _ _).symm }
  let ξ : ∀ {p p' : Λ} (s : p ⟶ p'),
      Cone (J ⋙ N) hN' p' (M.obj p) (Functor.congr_obj hM p) (b.map s) := fun {p p'} s =>
    { app := fun {q} r => M.map (s ≫ r) ≫ a.app q
      lies := fun {q} r => ((Lies.map hM (s ≫ r)).comp (ha q)).of_eq (by
        rw [b.map_comp, Category.comp_id])
      comm := fun {q q'} r κ => by
        have h := a.naturality κ
        have h' : M.map (J.map κ) ≫ a.app q' = a.app q ≫ N.map (J.map κ) := h
        rw [Category.assoc]
        change M.map (s ≫ r) ≫ a.app q ≫ N.map (J.map κ) = _
        rw [← h', ← Category.assoc, ← M.map_comp, Category.assoc] }
  choose α hα hu using fun p : Λ => K.existsUnique_of_cone hN' p (ν p) (ξ (𝟙 p))
  have hα' : ∀ (p : Λ) {q : 𝓛} (r : p ⟶ J.obj q), α p ≫ N.map r = M.map r ≫ a.app q :=
    fun p q r => ((hα p).2 r).trans (congrArg (fun t => M.map t ≫ a.app q) (Category.id_comp r))
  have hl : ∀ p, Lies (α p) (Functor.congr_obj hM p) (Functor.congr_obj hN p) (𝟙 _) :=
    fun p => (hα p).1.of_eq (b.map_id p)
  refine ⟨{ app := α, naturality := fun p p' s => ?_ }, hl, fun q => ?_⟩
  · refine (K.existsUnique_of_cone hN' p' (ν p') (ξ s)).unique ⟨?_, fun {q} r => ?_⟩
      ⟨?_, fun {q} r => ?_⟩
    · exact ((Lies.map hM s).comp (hl p')).of_eq (Category.comp_id _)
    · change (M.map s ≫ α p') ≫ N.map r = M.map (s ≫ r) ≫ a.app q
      rw [Category.assoc, hα', M.map_comp, Category.assoc]
    · exact ((hl p).comp (Lies.map hN s)).of_eq (Category.id_comp _)
    · change (α p ≫ N.map s) ≫ N.map r = M.map (s ≫ r) ≫ a.app q
      rw [Category.assoc, ← N.map_comp, hα']
  · have h := hα' (J.obj q) (𝟙 _)
    rw [N.map_id, M.map_id, Category.comp_id, Category.id_comp] at h
    exact h

end

end LabelCover

end HodgeAtoms.Stack.SieveDescent
