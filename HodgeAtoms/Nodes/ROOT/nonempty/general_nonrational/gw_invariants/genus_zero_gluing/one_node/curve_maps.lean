module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The curves of a family of marked maps indexed by a category. -/
noncomputable abbrev markedMapFamilyCurve {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ} {C : Type*}
    [Category C] (F : C ⥤ Fam(sY,n)) : C ⥤ Scheme.{0} where
  obj z := (F.obj z).fiber.of.obj.curve.total
  map f := markedMapCurveMap (F.map f)
  map_id z := by rw [CategoryTheory.Functor.map_id, markedMapCurveMap_id]
  map_comp f g := by rw [CategoryTheory.Functor.map_comp, markedMapCurveMap_comp]

private theorem over_base {X X' S S' T : Scheme.{0}} (e : S = T) (e' : S' = T) {f : X ⟶ X'}
    {p : X ⟶ S} {p' : X' ⟶ S'} (b : S ⟶ S') (hb : ∃ h, b = eqToHom h) (h : f ≫ p' = p ≫ b) :
    f ≫ p' ≫ eqToHom e' = p ≫ eqToHom e := by
  obtain ⟨_, rfl⟩ := hb
  rw [← Category.assoc, h, Category.assoc, eqToHom_trans]

private theorem mark_base {X X' S S' T : Scheme.{0}} (e : S = T) (e' : S' = T) {f : X ⟶ X'}
    {m : S ⟶ X} {m' : S' ⟶ X'} (b : S ⟶ S') (hb : ∃ h, b = eqToHom h) (h : m ≫ f = b ≫ m') :
    (eqToHom e.symm ≫ m) ≫ f = eqToHom e'.symm ≫ m' := by
  obtain ⟨_, rfl⟩ := hb
  rw [Category.assoc, h, ← Category.assoc, eqToHom_trans]

private theorem isPushout_base {S : Scheme.{0}} {S₁ S₂ S₀ : Over S} {X₁ X₂ X T : Scheme.{0}}
    (e₁ : S₁.left = T) (e₂ : S₂.left = T) (e₀ : S₀.left = T) (b₁ : S₁ ≅ S₀) (b₂ : S₂ ≅ S₀)
    (h₁ : ∃ h, b₁.hom.left = eqToHom h) (h₂ : ∃ h, b₂.hom.left = eqToHom h) {m₁ : S₁.left ⟶ X₁}
    {m₂ : S₂.left ⟶ X₂} {l : X₁ ⟶ X} {r : X₂ ⟶ X}
    (h : IsPushout (b₁.inv.left ≫ m₁) (b₂.inv.left ≫ m₂) l r) :
    IsPushout (eqToHom e₁.symm ≫ m₁) (eqToHom e₂.symm ≫ m₂) l r := by
  have k {S : Over S} (b : S ≅ S₀) (e : S.left = T) (h : ∃ h, b.hom.left = eqToHom h) :
      eqToHom e₀.symm ≫ b.inv.left = eqToHom e.symm := by
    obtain ⟨p, hp⟩ := h
    have i : b.hom.left ≫ b.inv.left = 𝟙 _ := congrArg (·.left) b.hom_inv_id
    rw [hp] at i
    rw [← cancel_epi (eqToHom e), ← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl]
    exact i
  refine h.of_iso (eqToIso e₀) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [← k b₁ e₁ h₁]
    simp
  · rw [← k b₂ e₂ h₂]
    simp

/-- Families of marked maps over one category that are glued at one node, naturally, give natural
closed immersions of the curves of the pieces, the given gluing maps, over the common bases, with the
curves glued along the two marks and the other marks carried to the marks of the glued curve. -/
theorem exists_glued_curve_maps_app {S Y : Scheme.{0}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A C₁ C₂ C : Type*} [Category A] [Category C₁]
    [Category C₂] [Category C] (X₁ : A ⥤ C₁) (X₂ : A ⥤ C₂) (X : A ⥤ C) (F₁ : C₁ ⥤ Fam(sY,n₁))
    (F₂ : C₂ ⥤ Fam(sY,n₂)) (F : C ⥤ Fam(sY,k))
    (glue : ∀ z, OneNodeGlued i₁ i₂ e ((X₁ ⋙ F₁).obj z) ((X₂ ⋙ F₂).obj z) ((X ⋙ F).obj z))
    (baseLeft : ∀ z, ∃ h, (glue z).baseLeft.hom.left = eqToHom h)
    (baseRight : ∀ z, ∃ h, (glue z).baseRight.hom.left = eqToHom h)
    (left_comm : ∀ {z w} (f : z ⟶ w), (glue z).left ≫ markedMapCurveMap ((X ⋙ F).map f) =
      markedMapCurveMap ((X₁ ⋙ F₁).map f) ≫ (glue w).left)
    (right_comm : ∀ {z w} (f : z ⟶ w), (glue z).right ≫ markedMapCurveMap ((X ⋙ F).map f) =
      markedMapCurveMap ((X₂ ⋙ F₂).map f) ≫ (glue w).right)
    (T : A → Scheme.{0}) (e₁ : ∀ z, (F₁.obj (X₁.obj z)).base.left = T z)
    (e₂ : ∀ z, (F₂.obj (X₂.obj z)).base.left = T z) (e₀ : ∀ z, (F.obj (X.obj z)).base.left = T z) :
    ∃ (L : X₁ ⋙ markedMapFamilyCurve F₁ ⟶ X ⋙ markedMapFamilyCurve F)
      (R : X₂ ⋙ markedMapFamilyCurve F₂ ⟶ X ⋙ markedMapFamilyCurve F),
      ((∀ z, L.app z = (glue z).left) ∧ ∀ z, R.app z = (glue z).right) ∧
      ((∀ z, L.app z ≫ (F.obj (X.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₀ z) =
        (F₁.obj (X₁.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₁ z)) ∧
      ∀ z, R.app z ≫ (F.obj (X.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₀ z) =
        (F₂.obj (X₂.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₂ z)) ∧
      ((∀ z, IsClosedImmersion (L.app z)) ∧ ∀ z, IsClosedImmersion (R.app z)) ∧
      (∀ z, IsPushout (eqToHom (e₁ z).symm ≫ (F₁.obj (X₁.obj z)).fiber.of.obj.curve.marking i₁)
        (eqToHom (e₂ z).symm ≫ (F₂.obj (X₂.obj z)).fiber.of.obj.curve.marking i₂) (L.app z)
        (R.app z)) ∧
      (∀ (t : {t // t ≠ i₁}) (z),
        (eqToHom (e₁ z).symm ≫ (F₁.obj (X₁.obj z)).fiber.of.obj.curve.marking t.1) ≫ L.app z =
          eqToHom (e₀ z).symm ≫ (F.obj (X.obj z)).fiber.of.obj.curve.marking (e (.inl t))) ∧
      ∀ (t : {t // t ≠ i₂}) (z),
        (eqToHom (e₂ z).symm ≫ (F₂.obj (X₂.obj z)).fiber.of.obj.curve.marking t.1) ≫ R.app z =
          eqToHom (e₀ z).symm ≫ (F.obj (X.obj z)).fiber.of.obj.curve.marking (e (.inr t)) :=
  ⟨{ app := fun z => (glue z).left, naturality := fun _ _ f => (left_comm f).symm },
    { app := fun z => (glue z).right, naturality := fun _ _ f => (right_comm f).symm },
    ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨fun z => over_base (e₁ z) (e₀ z) _ (baseLeft z) (glue z).left_base,
      fun z => over_base (e₂ z) (e₀ z) _ (baseRight z) (glue z).right_base⟩,
    ⟨fun z => (glue z).closed.2.1, fun z => (glue z).closed.2.2⟩,
    fun z => isPushout_base (e₁ z) (e₂ z) (e₀ z) _ _ (baseLeft z) (baseRight z) (glue z).isPushout,
    fun t z => mark_base (e₁ z) (e₀ z) _ (baseLeft z) ((glue z).left_mark t),
    fun t z => mark_base (e₂ z) (e₀ z) _ (baseRight z) ((glue z).right_mark t)⟩

/-- Families of marked maps over one category that are glued at one node, naturally, give natural
closed immersions of the curves of the pieces, over the common bases, with the curves glued along
the two marks and the other marks carried to the marks of the glued curve. -/
theorem exists_glued_curve_maps {S Y : Scheme.{0}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A C₁ C₂ C : Type*} [Category A] [Category C₁]
    [Category C₂] [Category C] (X₁ : A ⥤ C₁) (X₂ : A ⥤ C₂) (X : A ⥤ C) (F₁ : C₁ ⥤ Fam(sY,n₁))
    (F₂ : C₂ ⥤ Fam(sY,n₂)) (F : C ⥤ Fam(sY,k))
    (glue : ∀ z, OneNodeGlued i₁ i₂ e ((X₁ ⋙ F₁).obj z) ((X₂ ⋙ F₂).obj z) ((X ⋙ F).obj z))
    (baseLeft : ∀ z, ∃ h, (glue z).baseLeft.hom.left = eqToHom h)
    (baseRight : ∀ z, ∃ h, (glue z).baseRight.hom.left = eqToHom h)
    (left_comm : ∀ {z w} (f : z ⟶ w), (glue z).left ≫ markedMapCurveMap ((X ⋙ F).map f) =
      markedMapCurveMap ((X₁ ⋙ F₁).map f) ≫ (glue w).left)
    (right_comm : ∀ {z w} (f : z ⟶ w), (glue z).right ≫ markedMapCurveMap ((X ⋙ F).map f) =
      markedMapCurveMap ((X₂ ⋙ F₂).map f) ≫ (glue w).right)
    (T : A → Scheme.{0}) (e₁ : ∀ z, (F₁.obj (X₁.obj z)).base.left = T z)
    (e₂ : ∀ z, (F₂.obj (X₂.obj z)).base.left = T z) (e₀ : ∀ z, (F.obj (X.obj z)).base.left = T z) :
    ∃ (L : X₁ ⋙ markedMapFamilyCurve F₁ ⟶ X ⋙ markedMapFamilyCurve F)
      (R : X₂ ⋙ markedMapFamilyCurve F₂ ⟶ X ⋙ markedMapFamilyCurve F),
      ((∀ z, L.app z ≫ (F.obj (X.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₀ z) =
        (F₁.obj (X₁.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₁ z)) ∧
      ∀ z, R.app z ≫ (F.obj (X.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₀ z) =
        (F₂.obj (X₂.obj z)).fiber.of.obj.curve.toBase ≫ eqToHom (e₂ z)) ∧
      ((∀ z, IsClosedImmersion (L.app z)) ∧ ∀ z, IsClosedImmersion (R.app z)) ∧
      (∀ z, IsPushout (eqToHom (e₁ z).symm ≫ (F₁.obj (X₁.obj z)).fiber.of.obj.curve.marking i₁)
        (eqToHom (e₂ z).symm ≫ (F₂.obj (X₂.obj z)).fiber.of.obj.curve.marking i₂) (L.app z)
        (R.app z)) ∧
      (∀ (t : {t // t ≠ i₁}) (z),
        (eqToHom (e₁ z).symm ≫ (F₁.obj (X₁.obj z)).fiber.of.obj.curve.marking t.1) ≫ L.app z =
          eqToHom (e₀ z).symm ≫ (F.obj (X.obj z)).fiber.of.obj.curve.marking (e (.inl t))) ∧
      ∀ (t : {t // t ≠ i₂}) (z),
        (eqToHom (e₂ z).symm ≫ (F₂.obj (X₂.obj z)).fiber.of.obj.curve.marking t.1) ≫ R.app z =
          eqToHom (e₀ z).symm ≫ (F.obj (X.obj z)).fiber.of.obj.curve.marking (e (.inr t)) :=
  let ⟨L, R, _, rest⟩ := exists_glued_curve_maps_app X₁ X₂ X F₁ F₂ F glue baseLeft baseRight left_comm
    right_comm T e₁ e₂ e₀
  ⟨L, R, rest⟩

open TauCeti.AlgebraicGeometry.Spaces
variable {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}

private theorem gluedCurveOfTotal {S U V W : Scheme.{0}}
    (u : U = S) (v : V = S) (w : W = S)
    (A₁ : MarkedCurveFamily S n₁) (A₂ : MarkedCurveFamily S n₂) (A : MarkedCurveFamily S k)
    (P₁ : PointedPrestableFamily U n₁) (P₂ : PointedPrestableFamily V n₂) (P : PointedPrestableFamily W k)
    (l : P₁.total ⟶ P.total) (r : P₂.total ⟶ P.total)
    (t₁ : A₁.space.left.obj ≅ yoneda.obj P₁.total) (t₂ : A₂.space.left.obj ≅ yoneda.obj P₂.total)
    (t : A.space.left.obj ≅ yoneda.obj P.total)
    (b₁ : t₁.hom ≫ yoneda.map (P₁.toBase ≫ eqToHom u) = A₁.space.hom.hom)
    (b₂ : t₂.hom ≫ yoneda.map (P₂.toBase ≫ eqToHom v) = A₂.space.hom.hom)
    (b : t.hom ≫ yoneda.map (P.toBase ≫ eqToHom w) = A.space.hom.hom)
    (m₁ : ∀ j, (A₁.marking j).hom ≫ t₁.hom = yoneda.map (eqToHom u.symm ≫ P₁.marking j))
    (m₂ : ∀ j, (A₂.marking j).hom ≫ t₂.hom = yoneda.map (eqToHom v.symm ≫ P₂.marking j))
    (m : ∀ j, (A.marking j).hom ≫ t.hom = yoneda.map (eqToHom w.symm ≫ P.marking j))
    (lb : l ≫ P.toBase ≫ eqToHom w = P₁.toBase ≫ eqToHom u)
    (rb : r ≫ P.toBase ≫ eqToHom w = P₂.toBase ≫ eqToHom v)
    (po : IsPushout (eqToHom u.symm ≫ P₁.marking i₁) (eqToHom v.symm ≫ P₂.marking i₂) l r)
    (lm : ∀ j : {j // j ≠ i₁}, (eqToHom u.symm ≫ P₁.marking j.1) ≫ l =
      eqToHom w.symm ≫ P.marking (e (.inl j)))
    (rm : ∀ j : {j // j ≠ i₂}, (eqToHom v.symm ≫ P₂.marking j.1) ≫ r =
      eqToHom w.symm ≫ P.marking (e (.inr j))) :
    ∃ G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A,
      G.left.left.hom = t₁.hom ≫ yoneda.map l ≫ t.inv ∧
      G.right.left.hom = t₂.hom ≫ yoneda.map r ≫ t.inv := by
  subst U V W
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at b₁ b₂ b m₁ m₂ m lb rb po lm rm
  let L : A₁.space ⟶ A.space := Over.homMk (InducedCategory.homMk
    (t₁.hom ≫ yoneda.map l ≫ t.inv)) (by
      apply InducedCategory.Hom.ext
      change (t₁.hom ≫ yoneda.map l ≫ t.inv) ≫ A.space.hom.hom = _
      rw [← b, Category.assoc, Category.assoc, t.inv_hom_id_assoc, ← yoneda.map_comp, lb]
      exact b₁)
  let R : A₂.space ⟶ A.space := Over.homMk (InducedCategory.homMk
    (t₂.hom ≫ yoneda.map r ≫ t.inv)) (by
      apply InducedCategory.Hom.ext
      change (t₂.hom ≫ yoneda.map r ≫ t.inv) ≫ A.space.hom.hom = _
      rw [← b, Category.assoc, Category.assoc, t.inv_hom_id_assoc, ← yoneda.map_comp, rb]
      exact b₂)
  refine ⟨⟨L, R, fun j => ?_, fun j => ?_, ?_⟩, rfl, rfl⟩
  · apply InducedCategory.Hom.ext
    change (A₁.marking j.1).hom ≫ t₁.hom ≫ yoneda.map l ≫ t.inv = (A.marking _).hom
    rw [← Category.assoc, m₁, ← Category.assoc, ← yoneda.map_comp, lm, ← m, Category.assoc,
      t.hom_inv_id, Category.comp_id]
  · apply InducedCategory.Hom.ext
    change (A₂.marking j.1).hom ≫ t₂.hom ≫ yoneda.map r ≫ t.inv = (A.marking _).hom
    rw [← Category.assoc, m₂, ← Category.assoc, ← yoneda.map_comp, rm, ← m, Category.assoc,
      t.hom_inv_id, Category.comp_id]
  refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) PUnit (fun _ => S) (fun _ => 𝟙 S)
    (fun s => ⟨PUnit.unit, s, rfl⟩) (fun _ => inferInstance), fun _ => ?_⟩
  have chart {n : ℕ} (B : MarkedCurveFamily S n) (X : PointedPrestableFamily S n)
      (a : B.space.left.obj ≅ yoneda.obj X.total)
      (h : a.hom ≫ yoneda.map X.toBase = B.space.hom.hom)
      (k : ∀ j, (B.marking j).hom ≫ a.hom = yoneda.map (X.marking j)) :
      ∃ c, IsCurveChart B (𝟙 S) X c ∧ c.inv ≫ pullback.fst _ _ = a.inv := by
    let p := asIso (pullback.fst B.space.hom.hom (yoneda.map (𝟙 S)))
    refine ⟨p ≪≫ a, ⟨?_, fun j => ?_⟩, ?_⟩
    · rw [Iso.trans_hom, Category.assoc, h]
      have hp := pullback.condition (f := B.space.hom.hom) (g := yoneda.map (𝟙 S))
      simp only [yoneda.map_id, Category.comp_id] at hp
      exact hp
    · change yoneda.map (X.marking j) ≫ (p ≪≫ a).inv ≫ p.hom = _
      rw [← k, Iso.trans_inv, Category.assoc, Category.assoc, p.inv_hom_id, Category.comp_id,
        a.hom_inv_id, Category.comp_id, yoneda.map_id, Category.id_comp]
    · change (p ≪≫ a).inv ≫ p.hom = _
      simp
  obtain ⟨c₁,h₁,d₁⟩ := chart A₁ P₁ t₁ b₁ m₁
  obtain ⟨c₂,h₂,d₂⟩ := chart A₂ P₂ t₂ b₂ m₂
  obtain ⟨c,h,d⟩ := chart A P t b m
  refine ⟨P₁,P₂,P,c₁,c₂,c,l,r,⟨h₁,h₂,h⟩,po,?_,?_,h₁.map_inv_snd h l lb,h₂.map_inv_snd h r rb⟩
  · change yoneda.map l ≫ c.inv ≫ pullback.fst _ (yoneda.map (𝟙 S)) =
      c₁.inv ≫ pullback.fst _ (yoneda.map (𝟙 S)) ≫ L.left.hom
    rw [d, ← Category.assoc, d₁]
    exact (t₁.inv_hom_id_assoc _).symm
  · change yoneda.map r ≫ c.inv ≫ pullback.fst _ (yoneda.map (𝟙 S)) =
      c₂.inv ≫ pullback.fst _ (yoneda.map (𝟙 S)) ≫ R.left.hom
    rw [d, ← Category.assoc, d₂]
    exact (t₂.inv_hom_id_assoc _).symm

/-- The given pushout of schemes exhibits the identified families of marked curves as glued. -/
theorem OneNodeGlued.curveData {B Y S : Scheme.{0}} {p : Y ⟶ B}
    {a₁ : Fam(p,n₁)} {a₂ : Fam(p,n₂)} {a : Fam(p,k)}
    (G : OneNodeGlued i₁ i₂ e a₁ a₂ a)
    (hl : ∃ h, G.baseLeft.hom.left = eqToHom h) (hr : ∃ h, G.baseRight.hom.left = eqToHom h)
    (u : a₁.base.left = S) (v : a₂.base.left = S) (w : a.base.left = S)
    (A₁ : MarkedCurveFamily S n₁)
    (A₂ : MarkedCurveFamily S n₂)
    (A : MarkedCurveFamily S k)
    (t₁ : A₁.space.left.obj ≅ yoneda.obj a₁.fiber.of.obj.curve.total) (t₂ : A₂.space.left.obj ≅ yoneda.obj a₂.fiber.of.obj.curve.total)
    (t : A.space.left.obj ≅ yoneda.obj a.fiber.of.obj.curve.total)
    (b₁ : t₁.hom ≫ yoneda.map (a₁.fiber.of.obj.curve.toBase ≫ eqToHom u) = A₁.space.hom.hom)
    (b₂ : t₂.hom ≫ yoneda.map (a₂.fiber.of.obj.curve.toBase ≫ eqToHom v) = A₂.space.hom.hom)
    (b : t.hom ≫ yoneda.map (a.fiber.of.obj.curve.toBase ≫ eqToHom w) = A.space.hom.hom)
    (m₁ : ∀ j, (A₁.marking j).hom ≫ t₁.hom = yoneda.map (eqToHom u.symm ≫ a₁.fiber.of.obj.curve.marking j))
    (m₂ : ∀ j, (A₂.marking j).hom ≫ t₂.hom = yoneda.map (eqToHom v.symm ≫ a₂.fiber.of.obj.curve.marking j))
    (m : ∀ j, (A.marking j).hom ≫ t.hom = yoneda.map (eqToHom w.symm ≫ a.fiber.of.obj.curve.marking j))
    : ∃ J : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A,
      J.left.left.hom = t₁.hom ≫ yoneda.map G.left ≫ t.inv ∧
      J.right.left.hom = t₂.hom ≫ yoneda.map G.right ≫ t.inv := by
  exact gluedCurveOfTotal u v w A₁ A₂ A a₁.fiber.of.obj.curve a₂.fiber.of.obj.curve
    a.fiber.of.obj.curve G.left G.right t₁ t₂ t b₁ b₂ b m₁ m₂ m
    (over_base u w _ hl G.left_base) (over_base v w _ hr G.right_base)
    (isPushout_base u v w _ _ hl hr G.isPushout)
    (fun j => mark_base u w _ hl (G.left_mark j))
    (fun j => mark_base v w _ hr (G.right_mark j))

end HodgeAtoms
