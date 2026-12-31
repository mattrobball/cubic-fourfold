module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- A map of discrete models of categorical pullbacks along a map of discrete
bases gives an ordinary pullback of sets. -/
theorem isPullbackOfDiscreteFibreModels
    {E K U V : Type v} [Category.{w} E] [Category.{w} K] [Category.{w} U] [Category.{w} V]
    (F : E ⥤ K) (G : V ⥤ K) (A : U ⥤ V)
    (disc : ∀ {s t : U}, (s ⟶ t) → s = t)
    (thin : ∀ s t : V, Subsingleton (s ⟶ t))
    {X Y S T : Type u} (c : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (a : S ⟶ T)
    (comm : c ≫ q = p ≫ a)
    (j : S → U) (hj : Function.Injective j) (k : T → V)
    (ha : ∀ s, A.obj (j s) = k (a s))
    (r : X → CategoricalPullback F (A ⋙ G)) (t : Y → CategoricalPullback F G)
    (hp : ∀ x, (r x).snd = j (p x)) (hq : ∀ y, (t y).snd = k (q y))
    (hr : ∀ x y, (r x ⟶ r y) → x = y)
    (ht : ∀ x y, (t x ⟶ t y) → x = y)
    (surj : ∀ z, ∃ x, Nonempty (r x ⟶ z))
    (cmp : ∀ x, Nonempty (t (c x) ≅
      (⟨(r x).fst, A.obj (r x).snd, (r x).iso⟩ : CategoricalPullback F G))) :
    IsPullback c p q a := by
  let L : CategoricalPullback F (A ⋙ G) → CategoricalPullback F G :=
    fun z => ⟨z.fst, A.obj z.snd, z.iso⟩
  rw [Types.isPullback_iff]
  refine ⟨comm, ?_, ?_⟩
  · rintro x y ⟨hc, he⟩
    obtain ⟨ex⟩ := cmp x
    obtain ⟨ey⟩ := cmp y
    let m : L (r x) ⟶ L (r y) := ex.inv ≫ eqToHom (congrArg t hc) ≫ ey.hom
    let d : (r x).snd ⟶ (r y).snd :=
      eqToHom ((hp x).trans ((congrArg j he).trans (hp y).symm))
    apply hr x y
    refine ⟨m.fst, d, ?_⟩
    have hw := m.w
    have hd : m.snd = A.map d := (thin _ _).elim _ _
    rw [hd] at hw
    exact hw
  · intro y s h
    have e : (t y).snd = A.obj (j s) := (hq y).trans ((congrArg k h).trans (ha s).symm)
    let z : CategoricalPullback F (A ⋙ G) :=
      ⟨(t y).fst, j s, (t y).iso ≪≫ G.mapIso (eqToIso e)⟩
    obtain ⟨x, ⟨m⟩⟩ := surj z
    obtain ⟨ex⟩ := cmp x
    have n : L (r x) ⟶ L z := ⟨m.fst, A.map m.snd, m.w⟩
    have l : t y ≅ L z := by
      refine CategoricalPullback.mkIso (Iso.refl _) (eqToIso e) ?_
      exact (congrArg (fun k => k ≫ ((t y).iso ≪≫ G.mapIso (eqToIso e)).hom)
        (F.map_id (t y).fst)).trans (Category.id_comp _)
    exact ⟨x, ht _ _ (ex.hom ≫ n ≫ l.inv), hj ((hp x).symm.trans (disc m.snd))⟩

end HodgeAtoms.Stack
