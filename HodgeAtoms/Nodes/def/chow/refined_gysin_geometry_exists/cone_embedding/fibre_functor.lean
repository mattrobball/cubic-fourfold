module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-! # Fibre categories of the map from the cone pullback to the pulled-back deformation space

Everything here is about free categories and functors. -/

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- The square of functors `p : P ⥤ A`, `q : P ⥤ B` over `F : A ⥤ C`, `G : B ⥤ C` with isomorphisms `k` is
2-Cartesian, stated on objects and morphisms. -/
structure IsPullbackSquare {P A B C : Type*} [Category* P] [Category* A] [Category* B] [Category* C]
    (F : A ⥤ C) (G : B ⥤ C) (p : P ⥤ A) (q : P ⥤ B) (k : ∀ x, F.obj (p.obj x) ≅ G.obj (q.obj x)) :
    Prop where
  nat : ∀ {x y : P} (f : x ⟶ y), F.map (p.map f) ≫ (k y).hom = (k x).hom ≫ G.map (q.map f)
  inj : ∀ {x y : P} (f f' : x ⟶ y), p.map f = p.map f' → q.map f = q.map f' → f = f'
  full : ∀ {x y : P} (a : p.obj x ⟶ p.obj y) (b : q.obj x ⟶ q.obj y),
    F.map a ≫ (k y).hom = (k x).hom ≫ G.map b → ∃ f : x ⟶ y, p.map f = a ∧ q.map f = b
  ess : ∀ (a : A) (b : B) (i : F.obj a ≅ G.obj b), ∃ (x : P) (s : p.obj x ≅ a) (t : q.obj x ≅ b),
    F.map s.hom ≫ i.hom = (k x).hom ≫ G.map t.hom

/-- An equivalence onto the categorical pullback gives a 2-Cartesian square. -/
theorem IsPullbackSquare.of_isEquivalence {P A B C : Type*} [Category* P] [Category* A]
    [Category* B] [Category* C] {F : A ⥤ C} {G : B ⥤ C} (S : P ⥤ CategoricalPullback F G)
    [S.IsEquivalence] :
    IsPullbackSquare F G (S ⋙ CategoricalPullback.π₁ F G) (S ⋙ CategoricalPullback.π₂ F G)
      (fun x => (S.obj x).iso) where
  nat f := (S.map f).w
  inj f f' h h' := S.map_injective (CategoricalPullback.hom_ext h h')
  full a b h := ⟨S.preimage ⟨a, b, h⟩,
    congrArg (fun m => CategoricalPullback.Hom.fst m) (S.map_preimage _),
    congrArg (fun m => CategoricalPullback.Hom.snd m) (S.map_preimage _)⟩
  ess a b i := by
    let l : CategoricalPullback F G := ⟨a, b, i⟩
    let e : S.obj (S.objPreimage l) ≅ l := S.objObjPreimageIso l
    exact ⟨S.objPreimage l, (CategoricalPullback.π₁ F G).mapIso e,
      (CategoricalPullback.π₂ F G).mapIso e, e.hom.w⟩

section Square

variable {C W Y' Y Z D N P : Type*} [Category* C] [Category* W] [Category* Y'] [Category* Y]
  [Category* Z] [Category* D] [Category* N] [Category* P]
  {ζ : C ⥤ Y'} {I : Y' ⥤ Y} {J : C ⥤ D} {Q : D ⥤ Y} {G : Z ⥤ Y} {w : W ⥤ Z} {s : W ⥤ Y'}
  {tN : N ⥤ C} {pr : N ⥤ W} {p₁ : P ⥤ Z} {p₂ : P ⥤ D}
  {γ : ∀ c, I.obj (ζ.obj c) ≅ Q.obj (J.obj c)}
  {kN : ∀ n, ζ.obj (tN.obj n) ≅ s.obj (pr.obj n)} {kW : ∀ x, G.obj (w.obj x) ≅ I.obj (s.obj x)}
  {kP : ∀ x, G.obj (p₁.obj x) ≅ Q.obj (p₂.obj x)}
  {V : N ⥤ P} {e₁ : ∀ n, w.obj (pr.obj n) ≅ p₁.obj (V.obj n)}
  {e₂ : ∀ n, J.obj (tN.obj n) ≅ p₂.obj (V.obj n)}

/-- Let `N = C ×_{Y'} W`, `W = Z ×_Y Y'` and `P = Z ×_Y D`, where `C ⥤ D` lies over `Y' ⥤ Y`. The induced
functor `V : N ⥤ P` is fully faithful if `C ⥤ D` and `Y' ⥤ Y` are. -/
theorem fullyFaithful_of_pullback_squares [J.Full] [J.Faithful] [I.Full] [I.Faithful]
    (hγ : ∀ {c c'} (f : c ⟶ c'), I.map (ζ.map f) ≫ (γ c').hom = (γ c).hom ≫ Q.map (J.map f))
    (hN : IsPullbackSquare ζ s tN pr kN) (hW : IsPullbackSquare G I w s kW)
    (hP : IsPullbackSquare G Q p₁ p₂ kP)
    (h₁ : ∀ {n n'} (f : n ⟶ n'), w.map (pr.map f) ≫ (e₁ n').hom = (e₁ n).hom ≫ p₁.map (V.map f))
    (h₂ : ∀ {n n'} (f : n ⟶ n'), J.map (tN.map f) ≫ (e₂ n').hom = (e₂ n).hom ≫ p₂.map (V.map f))
    (h : ∀ n, G.map (e₁ n).hom ≫ (kP (V.obj n)).hom = (kW (pr.obj n)).hom ≫ I.map (kN n).inv ≫
      (γ (tN.obj n)).hom ≫ Q.map (e₂ n).hom) :
    V.Full ∧ V.Faithful := by
  refine ⟨⟨fun {n n'} f => ?_⟩, ⟨fun {n n' f f'} hf => ?_⟩⟩
  · let a : w.obj (pr.obj n) ⟶ w.obj (pr.obj n') := (e₁ n).hom ≫ p₁.map f ≫ (e₁ n').inv
    let c : tN.obj n ⟶ tN.obj n' := J.preimage ((e₂ n).hom ≫ p₂.map f ≫ (e₂ n').inv)
    have hc : J.map c = (e₂ n).hom ≫ p₂.map f ≫ (e₂ n').inv := J.map_preimage _
    have ha' : a ≫ (e₁ n').hom = (e₁ n).hom ≫ p₁.map f := by simp [a]
    have hc' : J.map c ≫ (e₂ n').hom = (e₂ n).hom ≫ p₂.map f := by simp [hc]
    let y : s.obj (pr.obj n) ⟶ s.obj (pr.obj n') := (kN n).inv ≫ ζ.map c ≫ (kN n').hom
    have e : I.map y ≫ I.map (kN n').inv = I.map (kN n).inv ≫ I.map (ζ.map c) := by
      rw [← I.map_comp, ← I.map_comp]
      exact congrArg (fun k => I.map k) (by simp [y])
    have hy : G.map a ≫ (kW (pr.obj n')).hom = (kW (pr.obj n)).hom ≫ I.map y := by
      rw [← cancel_mono (I.map (kN n').inv), ← cancel_mono (γ (tN.obj n')).hom,
        ← cancel_mono (Q.map (e₂ n').hom)]
      calc _ = G.map a ≫ G.map (e₁ n').hom ≫ (kP (V.obj n')).hom := by
            rw [h n']; simp only [Category.assoc]
        _ = G.map (e₁ n).hom ≫ (kP (V.obj n)).hom ≫ Q.map (p₂.map f) := by
            rw [← G.map_comp_assoc, ha', G.map_comp, Category.assoc, hP.nat]
        _ = _ := by
            rw [reassoc_of% (h n), ← Q.map_comp, ← hc', Q.map_comp]
            simp only [Category.assoc]
            rw [reassoc_of% e, reassoc_of% (hγ c)]
    obtain ⟨u, hu₁, hu₂⟩ := hW.full a y hy
    obtain ⟨l, hl₁, hl₂⟩ := hN.full c u (by rw [hu₂]; simp [y])
    refine ⟨l, hP.inj _ _ ?_ ?_⟩
    · rw [← cancel_epi (e₁ n).hom, ← h₁, hl₂, hu₁]
      exact ha'
    · rw [← cancel_epi (e₂ n).hom, ← h₂, hl₁]
      exact hc'
  · have k₁ : w.map (pr.map f) = w.map (pr.map f') := by
      rw [← cancel_mono (e₁ n').hom, h₁, h₁, hf]
    have k₂ : tN.map f = tN.map f' := J.map_injective (by
      rw [← cancel_mono (e₂ n').hom, h₂, h₂, hf])
    have k₃ : s.map (pr.map f) = s.map (pr.map f') := by
      rw [← cancel_epi (kN n).hom, ← hN.nat, ← hN.nat, k₂]
    exact hN.inj _ _ k₂ (hW.inj _ _ k₁ k₃)

/-- In the situation of `fullyFaithful_of_pullback_squares`, an object of `P` whose component in `D` comes
from `C` is in the image of `V`. -/
theorem exists_iso_of_pullback_squares (hG : ∀ {x y : P} (f : x ⟶ y), IsIso f)
    (hγ : ∀ {c c'} (f : c ⟶ c'), I.map (ζ.map f) ≫ (γ c').hom = (γ c).hom ≫ Q.map (J.map f))
    (hN : IsPullbackSquare ζ s tN pr kN) (hW : IsPullbackSquare G I w s kW)
    (hP : IsPullbackSquare G Q p₁ p₂ kP)
    (h : ∀ n, G.map (e₁ n).hom ≫ (kP (V.obj n)).hom = (kW (pr.obj n)).hom ≫ I.map (kN n).inv ≫
      (γ (tN.obj n)).hom ≫ Q.map (e₂ n).hom)
    (x : P) (c : C) (d : J.obj c ≅ p₂.obj x) : ∃ n, Nonempty (V.obj n ≅ x) := by
  obtain ⟨x', p, q, hpq⟩ := hW.ess (p₁.obj x) (ζ.obj c)
    (kP x ≪≫ Q.mapIso d.symm ≪≫ (γ c).symm)
  obtain ⟨n, a, b, hab⟩ := hN.ess c x' q.symm
  have hpq' : G.map p.hom ≫ (kP x).hom =
      (kW x').hom ≫ I.map q.hom ≫ (γ c).hom ≫ Q.map d.hom := by
    have e : (kP x ≪≫ Q.mapIso d.symm ≪≫ (γ c).symm).hom ≫ (γ c).hom ≫ Q.map d.hom =
        (kP x).hom := by simp [← Q.map_comp]
    rw [← reassoc_of% hpq, e]
  have hab' : s.map b.hom ≫ q.hom = (kN n).inv ≫ ζ.map a.hom := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hab]
    simp
  obtain ⟨f, -, -⟩ := hP.full (x := V.obj n) (y := x) ((e₁ n).inv ≫ w.map b.hom ≫ p.hom)
    ((e₂ n).inv ≫ J.map a.hom ≫ d.hom) (by
      rw [← cancel_epi (G.map (e₁ n).hom), reassoc_of% (h n)]
      calc _ = G.map (w.map b.hom) ≫ G.map p.hom ≫ (kP x).hom := by
            simp only [← Category.assoc, ← G.map_comp, Iso.hom_inv_id, Category.id_comp]
        _ = (kW (pr.obj n)).hom ≫ I.map (s.map b.hom ≫ q.hom) ≫ (γ c).hom ≫ Q.map d.hom := by
            rw [hpq', reassoc_of% (hW.nat b.hom), I.map_comp, Category.assoc]
        _ = (kW (pr.obj n)).hom ≫ I.map (kN n).inv ≫ (γ (tN.obj n)).hom ≫ Q.map (J.map a.hom) ≫
              Q.map d.hom := by
            rw [hab', I.map_comp, Category.assoc, reassoc_of% (hγ a.hom)]
        _ = _ := by
            simp only [← Q.map_comp, Iso.hom_inv_id_assoc])
  exact ⟨n, ⟨@asIso _ _ _ _ f (hG f)⟩⟩

end Square

/-- A square whose left and right functors are fully faithful is 2-Cartesian if every object of the
lower left corner whose image comes from the upper right corner comes from the upper left corner. -/
theorem isEquivalence_of_fullyFaithful {A B D Y : Type*} [Category* A] [Category* B] [Category* D]
    [Category* Y] (R : B ⥤ Y) (M : D ⥤ Y) [R.Full] [R.Faithful] (S : A ⥤ CategoricalPullback R M)
    (T : A ⥤ D) [T.Full] [T.Faithful] (e : S ⋙ CategoricalPullback.π₂ R M ≅ T)
    (h : ∀ b d, Nonempty (R.obj b ≅ M.obj d) → ∃ a, Nonempty (T.obj a ≅ d)) :
    S.IsEquivalence := by
  let q := CategoricalPullback.π₂ R M
  have hqf : q.Faithful := ⟨fun {x y f g} e => by
    have e' : f.snd = g.snd := e
    refine CategoricalPullback.hom_ext (R.map_injective ?_) e'
    rw [← cancel_mono y.iso.hom, f.w, g.w, e']⟩
  have hqF : q.Full := ⟨fun {x y} f => ⟨⟨R.preimage (x.iso.hom ≫ M.map f ≫ y.iso.inv), f, by
    rw [R.map_preimage]
    exact (Category.assoc _ _ _).trans (congrArg (fun k => x.iso.hom ≫ k)
      ((Category.assoc _ _ _).trans ((congrArg (fun k => M.map f ≫ k) y.iso.inv_hom_id).trans
        (Category.comp_id _))))⟩, rfl⟩⟩
  have hF : (S ⋙ q).Full := Functor.Full.of_iso e.symm
  have hf : (S ⋙ q).Faithful := Functor.Faithful.of_iso e.symm
  have : S.Faithful := Functor.Faithful.of_comp S q
  have : S.Full := Functor.Full.of_comp_faithful S q
  have : S.EssSurj := ⟨fun x => by
    obtain ⟨a, ⟨k⟩⟩ := h x.fst x.snd ⟨x.iso⟩
    exact ⟨a, ⟨q.preimageIso (e.app a ≪≫ k)⟩⟩⟩
  exact { }

end HodgeAtoms.Stack
