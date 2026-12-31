module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid.Basic

public section
open CategoryTheory Limits
namespace HodgeAtoms.Stack

/-- A map of cospans of groupoids whose second leg is a cartesian square induces a cartesian square on the first
projections of the categorical pullbacks. The first leg is arbitrary. -/
@[blueprint "HodgeAtoms.Stack.categoricalPullback_cube_fst"]
theorem categoricalPullback_cube_fst
    {M₁ M₂ C₁ C₂ B₁ B₂ : Type 1}
    [Category.{0} M₁] [Category.{0} M₂] [Category.{0} C₁] [Category.{0} C₂]
    [Category.{0} B₁] [Category.{0} B₂]
    [IsGroupoid M₁] [IsGroupoid M₂] [IsGroupoid C₁] [IsGroupoid C₂]
    [IsGroupoid B₁] [IsGroupoid B₂]
    (p₁ : M₁ ⥤ B₁) (q₁ : C₁ ⥤ B₁) (p₂ : M₂ ⥤ B₂) (q₂ : C₂ ⥤ B₂)
    (m : M₂ ⥤ M₁) (c : C₂ ⥤ C₁) (b : B₂ ⥤ B₁)
    (e : m ⋙ p₁ ≅ p₂ ⋙ b) (d : c ⋙ q₁ ≅ q₂ ⋙ b)
    (L : CategoricalPullback p₂ q₂ ⥤ CategoricalPullback p₁ q₁)
    (a : L ⋙ CategoricalPullback.π₁ p₁ q₁ ≅ CategoricalPullback.π₁ p₂ q₂ ⋙ m)
    (r : L ⋙ CategoricalPullback.π₂ p₁ q₁ ≅ CategoricalPullback.π₂ p₂ q₂ ⋙ c)
    (cube : ∀ x, p₁.map (a.hom.app x) ≫ e.hom.app x.fst ≫ b.map x.iso.hom =
        (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd)
    (hc : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback q₁ b C₂).obj
      ⟨c, q₂, d⟩).IsEquivalence) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₁ p₁ q₁) m (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₁ p₂ q₂, a⟩).IsEquivalence := by
  set T := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback q₁ b C₂).obj ⟨c, q₂, d⟩
    with hT
  have hTe : T.IsEquivalence := hc
  refine { faithful := ⟨fun {x y h h'} H => ?_⟩, full := ⟨fun {x y} k => ?_⟩, essSurj := ⟨fun z => ?_⟩ }
  · have h1 : h.fst = h'.fst := congrArg CategoricalPullback.Hom.snd H
    have h2 : L.map h = L.map h' := congrArg CategoricalPullback.Hom.fst H
    refine CategoricalPullback.hom_ext h1 (T.map_injective (CategoricalPullback.hom_ext ?_ ?_))
    · change c.map h.snd = c.map h'.snd
      have n : (L.map h).snd ≫ r.hom.app y = r.hom.app x ≫ c.map h.snd := r.hom.naturality h
      have n' : (L.map h').snd ≫ r.hom.app y = r.hom.app x ≫ c.map h'.snd := r.hom.naturality h'
      refine (cancel_epi (r.hom.app x)).mp ?_
      exact n.symm.trans ((congrArg (fun k => CategoricalPullback.Hom.snd k ≫ r.hom.app y) h2).trans n')
    · change q₂.map h.snd = q₂.map h'.snd
      rw [← cancel_epi x.iso.hom, ← h.w, ← h'.w, h1]
  · obtain ⟨k₁, k₂, kw⟩ := k
    change (L.obj x) ⟶ (L.obj y) at k₁
    change x.fst ⟶ y.fst at k₂
    replace kw : k₁.fst ≫ a.hom.app y = a.hom.app x ≫ m.map k₂ := kw
    have ne : p₁.map (m.map k₂) ≫ e.hom.app y.fst = e.hom.app x.fst ≫ b.map (p₂.map k₂) :=
      e.hom.naturality k₂
    have cx : p₁.map (a.hom.app x) ≫ e.hom.app x.fst ≫ b.map x.iso.hom =
      (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd := cube x
    have cy : p₁.map (a.hom.app y) ≫ e.hom.app y.fst ≫ b.map y.iso.hom =
      (L.obj y).iso.hom ≫ q₁.map (r.hom.app y) ≫ d.hom.app y.snd := cube y
    have aux : ∀ {A B C D E F A' B' C' D' E' F' : B₁} (l : A ≅ B) (ρ : B ≅ C) (δ : C ⟶ F) (α : A ⟶ D)
        (ε : D ⟶ E) (i : E ≅ F) (l' : A' ⟶ B') (ρ' : B' ⟶ C') (δ' : C' ⟶ F') (α' : A' ⟶ D')
        (ε' : D' ⟶ E') (i' : E' ⟶ F') (u : A ⟶ A') (v : B ⟶ B') (w : D ⟶ D') (t : E ⟶ E'),
        u ≫ l' = l.hom ≫ v → u ≫ α' = α ≫ w → w ≫ ε' = ε ≫ t →
        α ≫ ε ≫ i.hom = l.hom ≫ ρ.hom ≫ δ → α' ≫ ε' ≫ i' = l' ≫ ρ' ≫ δ' →
        (ρ.inv ≫ v ≫ ρ') ≫ δ' = δ ≫ i.inv ≫ t ≫ i' := by
      intro A B C D E F A' B' C' D' E' F' l ρ δ α ε i l' ρ' δ' α' ε' i' u v w t h1 h2 h3 h4 h5
      rw [← cancel_epi ρ.hom, ← cancel_epi l.hom]
      calc l.hom ≫ ρ.hom ≫ (ρ.inv ≫ v ≫ ρ') ≫ δ' = (l.hom ≫ v) ≫ ρ' ≫ δ' := by simp
        _ = u ≫ α' ≫ ε' ≫ i' := by rw [← h1, Category.assoc, ← h5]
        _ = α ≫ ε ≫ t ≫ i' := by rw [reassoc_of% h2, reassoc_of% h3]
        _ = (α ≫ ε ≫ i.hom) ≫ i.inv ≫ t ≫ i' := by simp
        _ = _ := by rw [h4]; simp
    have tw : q₁.map (r.inv.app x ≫ k₁.snd ≫ r.hom.app y) ≫ d.hom.app y.snd =
        d.hom.app x.snd ≫ b.map (x.iso.inv ≫ p₂.map k₂ ≫ y.iso.hom) := by
      have m1 : q₁.map (r.inv.app x ≫ k₁.snd ≫ r.hom.app y) =
          q₁.map (r.inv.app x) ≫ q₁.map k₁.snd ≫ q₁.map (r.hom.app y) :=
        (q₁.map_comp _ _).trans (congrArg (fun t => q₁.map (r.inv.app x) ≫ t) (q₁.map_comp _ _))
      have m2 : b.map (x.iso.inv ≫ p₂.map k₂ ≫ y.iso.hom) =
          b.map x.iso.inv ≫ b.map (p₂.map k₂) ≫ b.map y.iso.hom :=
        (b.map_comp _ _).trans (congrArg (fun t => b.map x.iso.inv ≫ t) (b.map_comp _ _))
      have h2 : p₁.map k₁.fst ≫ p₁.map (a.hom.app y) = p₁.map (a.hom.app x) ≫ p₁.map (m.map k₂) :=
        (p₁.map_comp _ _).symm.trans ((congrArg (fun t => p₁.map t) kw).trans (p₁.map_comp _ _))
      exact (congrArg (fun t => t ≫ d.hom.app y.snd) m1).trans
        ((aux (L.obj x).iso (q₁.mapIso (r.app x)) (d.hom.app x.snd) (p₁.map (a.hom.app x))
          (e.hom.app x.fst) (b.mapIso x.iso) (L.obj y).iso.hom (q₁.map (r.hom.app y)) (d.hom.app y.snd)
          (p₁.map (a.hom.app y)) (e.hom.app y.fst) (b.map y.iso.hom) (p₁.map k₁.fst) (q₁.map k₁.snd)
          (p₁.map (m.map k₂)) (b.map (p₂.map k₂)) k₁.w h2 ne cx cy).trans
          (congrArg (fun t => d.hom.app x.snd ≫ t) m2.symm))
    let t : T.obj x.snd ⟶ T.obj y.snd :=
      ⟨r.inv.app x ≫ k₁.snd ≫ r.hom.app y, x.iso.inv ≫ p₂.map k₂ ≫ y.iso.hom, tw⟩
    obtain ⟨s, hs⟩ := T.map_surjective t
    have hs1 : c.map s = r.inv.app x ≫ k₁.snd ≫ r.hom.app y :=
      congrArg CategoricalPullback.Hom.fst hs
    have hs2 : q₂.map s = x.iso.inv ≫ p₂.map k₂ ≫ y.iso.hom :=
      congrArg CategoricalPullback.Hom.snd hs
    let h : x ⟶ y := ⟨k₂, s, by rw [hs2, Iso.hom_inv_id_assoc]⟩
    refine ⟨h, CategoricalPullback.hom_ext (CategoricalPullback.hom_ext ?_ ?_) rfl⟩
    · change (L.map h).fst = k₁.fst
      refine (cancel_mono (a.hom.app y)).mp ?_
      exact (a.hom.naturality h).trans kw.symm
    · change (L.map h).snd = k₁.snd
      refine (cancel_mono (r.hom.app y)).mp ?_
      refine (r.hom.naturality h).trans ?_
      exact (congrArg (fun t => r.hom.app x ≫ t) hs1).trans ((r.app x).hom_inv_id_assoc _)
  · let w₀ : CategoricalPullback q₁ b :=
      ⟨z.fst.snd, p₂.obj z.snd, z.fst.iso.symm ≪≫ p₁.mapIso z.iso ≪≫ e.app z.snd⟩
    let s := T.objPreimage w₀
    let σ : T.obj s ≅ w₀ := T.objObjPreimageIso w₀
    let σ₁ : c.obj s ≅ z.fst.snd := (CategoricalPullback.π₁ q₁ b).mapIso σ
    let σ₂ : q₂.obj s ≅ p₂.obj z.snd := (CategoricalPullback.π₂ q₁ b).mapIso σ
    have σw : q₁.map σ₁.hom ≫ z.fst.iso.inv ≫ p₁.map z.iso.hom ≫ e.hom.app z.snd =
      d.hom.app s ≫ b.map σ₂.hom := σ.hom.w
    let x : CategoricalPullback p₂ q₂ := ⟨z.snd, s, σ₂.symm⟩
    have cx : p₁.map (a.hom.app x) ≫ e.hom.app z.snd ≫ b.map σ₂.inv =
      (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app s := cube x
    have aux : ∀ {W W' X Y Z V : B₁} (s : W ⟶ X) (i : Y ≅ X) (j : Y ≅ Z) (l : Z ≅ V) (D : W ⟶ W')
        (R : W' ⟶ V), s ≫ i.inv ≫ j.hom ≫ l.hom = D ≫ R → s = D ≫ R ≫ l.inv ≫ j.inv ≫ i.hom := by
      intro W W' X Y Z V s i j l D R h
      rw [← reassoc_of% h]
      simp
    have aux2 : ∀ {U V W X Y Z T : B₁} (α : U ⟶ V) (E : V ≅ W) (B : X ≅ W) (l : U ⟶ Y) (ρ : Y ⟶ Z)
        (D : Z ⟶ X) (ζ : V ⟶ T), α ≫ E.hom ≫ B.inv = l ≫ ρ ≫ D →
        α ≫ ζ = l ≫ ρ ≫ D ≫ B.hom ≫ E.inv ≫ ζ := by
      intro U V W X Y Z T α E B l ρ D ζ h
      rw [← reassoc_of% h]
      simp
    have hq : q₁.map σ₁.hom =
        d.hom.app s ≫ b.map σ₂.hom ≫ e.inv.app z.snd ≫ p₁.map z.iso.inv ≫ z.fst.iso.hom :=
      aux (q₁.map σ₁.hom) z.fst.iso (p₁.mapIso z.iso) (e.app z.snd) (d.hom.app s) (b.map σ₂.hom) σw
    refine ⟨x, ⟨CategoricalPullback.mkIso
      (CategoricalPullback.mkIso (a.app x ≪≫ z.iso.symm) (r.app x ≪≫ σ₁) ?_) (Iso.refl _) ?_⟩⟩
    · change p₁.map (a.hom.app x ≫ z.iso.inv) ≫ z.fst.iso.hom =
        (L.obj x).iso.hom ≫ q₁.map (r.hom.app x ≫ σ₁.hom)
      refine ((congrArg (fun t => t ≫ z.fst.iso.hom) (p₁.map_comp _ _)).trans (Category.assoc _ _ _)).trans
        ((aux2 (p₁.map (a.hom.app x)) (e.app z.snd) (b.mapIso σ₂) (L.obj x).iso.hom
          (q₁.map (r.hom.app x)) (d.hom.app s) (p₁.map z.iso.inv ≫ z.fst.iso.hom) cx).trans ?_)
      exact congrArg (fun t => (L.obj x).iso.hom ≫ t)
        ((congrArg (fun t => q₁.map (r.hom.app x) ≫ t) hq.symm).trans (q₁.map_comp _ _).symm)
    · change (a.hom.app x ≫ z.iso.inv) ≫ z.iso.hom = a.hom.app x ≫ m.map (𝟙 z.snd)
      exact (Category.assoc _ _ _).trans
        (congrArg (fun t => a.hom.app x ≫ t) (z.iso.inv_hom_id.trans (m.map_id _).symm))

end HodgeAtoms.Stack
