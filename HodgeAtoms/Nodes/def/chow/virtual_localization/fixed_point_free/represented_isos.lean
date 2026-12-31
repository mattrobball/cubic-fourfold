module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u v w

/-- An arrow scheme representing the isomorphisms between the members of a
family acquires a groupoid structure. No separatedness or étaleness is required. -/
theorem exists_groupoidScheme_of_represented_isos
    {S : Scheme.{u}} {U R : Over S} (s t : R ⟶ U)
    {D : Over S → Type w} [∀ W, Category.{v} (D W)]
    (B : ∀ W : Over S, (W ⟶ U) → D W)
    (r : ∀ {W : Over S} {x y : W ⟶ U}, (B W x ≅ B W y) → (W ⟶ R))
    (hs : ∀ {W : Over S} {x y : W ⟶ U} (e : B W x ≅ B W y), r e ≫ s = x)
    (ht : ∀ {W : Over S} {x y : W ⟶ U} (e : B W x ≅ B W y), r e ≫ t = y)
    (hinj : ∀ {W : Over S} {x y : W ⟶ U}, Function.Injective (r (x := x) (y := y)))
    (hex : ∀ {W : Over S} (a : W ⟶ R) {x y : W ⟶ U}, a ≫ s = x → a ≫ t = y →
      ∃ e : B W x ≅ B W y, r e = a)
    (P : ∀ {W V : Over S}, (V ⟶ W) → D W ⥤ D V)
    (b : ∀ {W V : Over S} (f : V ⟶ W) (x : W ⟶ U) (x' : V ⟶ U) (_ : f ≫ x = x'),
      (P f).obj (B W x) ≅ B V x')
    (hn : ∀ {W V : Over S} (f : V ⟶ W) {x y : W ⟶ U} (e : B W x ≅ B W y)
      {x' y' : V ⟶ U} (hx : f ≫ x = x') (hy : f ≫ y = y'),
      f ≫ r e = r ((b f x x' hx).symm ≪≫ (P f).mapIso e ≪≫ b f y y' hy)) :
    ∃ G : Stacks.Groupoids.GroupoidScheme S, ∃ (ho : G.objects = U) (ha : G.arrows = R),
      G.source ≫ eqToHom ho = eqToHom ha ≫ s ∧ G.target ≫ eqToHom ho = eqToHom ha ≫ t := by
  let i := r (Iso.refl (B U (𝟙 U)))
  obtain ⟨a, ha⟩ := hex (𝟙 R) (Category.id_comp s) (Category.id_comp t)
  let j := r a.symm
  let l := pullback.fst s t
  let k := pullback.snd s t
  obtain ⟨d, hd⟩ := hex l (pullback.condition (f := s) (g := t)) rfl
  obtain ⟨c, hc⟩ := hex k rfl rfl
  let m := r (c ≪≫ d)
  have unit {W : Over S} (x : W ⟶ U) : x ≫ i = r (Iso.refl (B W x)) := by
    refine (hn x (Iso.refl (B U (𝟙 U))) (Category.comp_id x) (Category.comp_id x)).trans ?_
    rw [Functor.mapIso_refl, Iso.refl_trans, Iso.symm_self_id]
  have inverse {W : Over S} {x y : W ⟶ U} (e : B W x ≅ B W y) :
      r e ≫ j = r e.symm := by
    have h := hn (r e) a (hs e) (ht e)
    rw [ha, Category.comp_id] at h
    have he := (hinj h)
    refine (hn (r e) a.symm (ht e) (hs e)).trans ?_
    apply congrArg r
    refine Eq.trans ?_ (congrArg Iso.symm he).symm
    rw [Iso.trans_symm, Iso.trans_symm, Iso.symm_symm_eq, Functor.mapIso_symm, Iso.trans_assoc]
  have mul {W : Over S} (p : W ⟶ pullback s t) {x y z : W ⟶ U}
      (e : B W x ≅ B W y) (f : B W y ≅ B W z) (h₁ : p ≫ l = r f)
      (h₂ : p ≫ k = r e) : p ≫ m = r (e ≪≫ f) := by
    have hx : p ≫ k ≫ s = x := by rw [← Category.assoc, h₂, hs]
    have hy : p ≫ k ≫ t = y := by rw [← Category.assoc, h₂, ht]
    have hz : p ≫ l ≫ t = z := by rw [← Category.assoc, h₁, ht]
    have he := hn p c hx hy
    have hf := hn p d hy hz
    rw [hc, h₂] at he
    rw [hd, h₁] at hf
    refine (hn p (c ≪≫ d) hx hz).trans ?_
    apply congrArg r
    rw [hinj he, hinj hf, Functor.mapIso_trans]
    simp only [k, Iso.trans_assoc, Iso.self_symm_id_assoc]
  have op {W : Over S} (g h : W ⟶ R) (w : g ≫ s = h ≫ t)
      {x y z : W ⟶ U} (e : B W x ≅ B W y) (f : B W y ≅ B W z)
      (hg : g = r f) (hh : h = r e) :
      pullback.lift g h w ≫ m = r (e ≪≫ f) :=
    mul _ e f ((pullback.lift_fst _ _ _).trans hg) ((pullback.lift_snd _ _ _).trans hh)
  have hj : j ≫ s = t := hs a.symm
  have hj' : j ≫ t = s := ht a.symm
  refine ⟨⟨U, R, s, t, m, i, j, hs (Iso.refl (B U (𝟙 U))), ht (Iso.refl (B U (𝟙 U))), hj, hj', hs (c ≪≫ d), ht (c ≪≫ d), ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, by simp, by simp⟩
  · intro W f w
    obtain ⟨e, he⟩ := hex f rfl rfl
    exact (op _ _ w e (Iso.refl _) ((Category.assoc f t i).symm.trans (unit _)) he.symm).trans (by rw [Iso.trans_refl, he])
  · intro W f w
    obtain ⟨e, he⟩ := hex f rfl rfl
    exact (op _ _ w (Iso.refl _) e he.symm ((Category.assoc f s i).symm.trans (unit _))).trans (by rw [Iso.refl_trans, he])
  · intro W f w
    obtain ⟨e, he⟩ := hex f rfl rfl
    have hi : f ≫ j = r e.symm := (congrArg (· ≫ j) he.symm).trans (inverse e)
    refine (op _ _ w e e.symm hi he.symm).trans ?_
    rw [Iso.self_symm_id, ← Category.assoc f _ i, unit]
  · intro W f w
    obtain ⟨e, he⟩ := hex f rfl rfl
    have hi : f ≫ j = r e.symm := (congrArg (· ≫ j) he.symm).trans (inverse e)
    refine (op _ _ w e.symm e he.symm hi).trans ?_
    rw [Iso.symm_self_id, ← Category.assoc f _ i, unit]
  · intro W f g h wfg wgh w₁ w₂
    obtain ⟨e, he⟩ := hex h rfl rfl
    obtain ⟨v, hv⟩ := hex g wgh rfl
    obtain ⟨u, hu⟩ := hex f wfg rfl
    have hfg := op _ _ wfg v u hu.symm hv.symm
    have hgh := op _ _ wgh e v hv.symm he.symm
    exact (op _ _ w₁ e (v ≪≫ u) hfg he.symm).trans
      ((congrArg r (Iso.trans_assoc e v u).symm).trans
        (op _ _ w₂ (e ≪≫ v) u hu.symm hgh).symm)

end HodgeAtoms.Stack
