module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Logic.Equiv.Basic

public section

namespace HodgeAtoms

open CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃ w w'

/-- Split descent for compatible families. Charts `C` carry sets `Ko C` identified with
sections of a presheaf along a diagram `D`. If one chart `U` with lift `p` receives every
lift, has a split section `σ` and a two-fold kernel pair `E`, and every chart is joined to
`σ` of its lifted point by a map to a further level, then reading a compatible family at
`(U, p)` and pulling back along `σ` is bijective. -/
@[blueprint "relative_cech_split_descent_core"]
theorem splitDescent_bijective {A : Type u₁} [Category.{v₁} A] {I : Type u₂} [Category.{v₂} I]
    {Q : Type u₃} [Category.{v₃} Q] (D : I ⥤ A)
    (lf : Q → A) (lfm : ∀ {E C : Q}, (E ⟶ C) → (lf E ⟶ lf C))
    (dg : Q → I) (dgm : ∀ {E C : Q}, (E ⟶ C) → (dg E ⟶ dg C))
    (hm : ∀ C, lf C ⟶ D.obj (dg C))
    (hw : ∀ {E C : Q} (r : E ⟶ C), hm E ≫ D.map (dgm r) = lfm r ≫ hm C)
    (Ko : Q → Type w) (res : ∀ {E C : Q}, (E ⟶ C) → Ko C → Ko E)
    {W : A} (Po : Q → Type w') (Pm : ∀ {E C : Q}, (E ⟶ C) → Po C → Po E)
    (lm : ∀ {C : Q}, Po C → (lf C ⟶ W))
    (lm_map : ∀ {E C : Q} (r : E ⟶ C) (l : Po C), lfm r ≫ lm l = lm (Pm r l))
    (Sec : ∀ (n : I) {T : A}, (T ⟶ D.obj n) → Type w)
    (pl : ∀ (n : I) {T T' : A} (t : T' ⟶ T) {q : T ⟶ D.obj n} {s : T' ⟶ D.obj n},
      t ≫ q = s → Sec n q → Sec n s)
    (pl_id : ∀ (n : I) {T : A} (q : T ⟶ D.obj n) (h : 𝟙 T ≫ q = q) (z : Sec n q), pl n (𝟙 T) h z = z)
    (pl_comp : ∀ (n : I) {T₁ T₂ T₃ : A} (t : T₁ ⟶ T₂) (t' : T₂ ⟶ T₃) (t'' : T₁ ⟶ T₃)
      {q : T₃ ⟶ D.obj n} {q' : T₂ ⟶ D.obj n} {q'' : T₁ ⟶ D.obj n}
      (h : t' ≫ q = q') (h' : t ≫ q' = q'') (_ : t ≫ t' = t'') (h'' : t'' ≫ q = q'') (z : Sec n q),
      pl n t h' (pl n t' h z) = pl n t'' h'' z)
    (θ : ∀ C, Ko C ≃ Sec (dg C) (hm C))
    (tr : ∀ {m n : I} (φ : m ⟶ n) {T : A} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n),
      q ≫ D.map φ = q' → Sec n q' → Sec m q)
    (hθr : ∀ {E C : Q} (r : E ⟶ C) (x : Ko C), θ E (res r x) =
      tr (dgm r) (hm E) (lfm r ≫ hm C) (hw r) (pl _ (lfm r) rfl (θ C x)))
    (htrT : ∀ {m n : I} (φ : m ⟶ n) {T T' : A} (t : T' ⟶ T) (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n)
      (h : q ≫ D.map φ = q') (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : t ≫ q = s)
      (h₂ : t ≫ q' = s') (h' : s ≫ D.map φ = s') (z : Sec n q'),
      tr φ s s' h' (pl n t h₂ z) = pl m t h₁ (tr φ q q' h z))
    (htrc : ∀ {m n k : I} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k) (_ : φ ≫ ψ = χ) {T : A}
      (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (q'' : T ⟶ D.obj k) (h : q ≫ D.map φ = q')
      (h' : q' ≫ D.map ψ = q'') (h'' : q ≫ D.map χ = q'') (z : Sec k q''),
      tr χ q q'' h'' z = tr φ q q' h (tr ψ q' q'' h' z))
    (htrb : ∀ {m n : I} (φ : m ⟶ n) {T : A} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n)
      (h : q ≫ D.map φ = q'), Function.Bijective (tr φ q q' h))
    (U E : Q) (p : Po U) (d₀ d₁ : E ⟶ U) (σ : W ⟶ lf U)
    (hfac : ∀ (C : Q) (l : Po C), ∃ k : C ⟶ U, Pm k p = l) (hedge : Pm d₀ p = Pm d₁ p)
    (g : lf U ⟶ lf E) (hg0 : g ≫ lfm d₀ = 𝟙 _) (hg1 : g ≫ lfm d₁ = lm p ≫ σ)
    (hσ : σ ≫ lm p = 𝟙 W)
    (J : I → I) (ι : ∀ n, J n ⟶ n) (v : ∀ n, J n ⟶ dg U)
    (Jm : ∀ {m n : I}, (m ⟶ n) → (J m ⟶ J n))
    (q : ∀ C, Po C → (lf C ⟶ D.obj (J (dg C))))
    (hJι : ∀ {m n : I} (r : m ⟶ n), Jm r ≫ ι n = ι m ≫ r)
    (hJv : ∀ {m n : I} (r : m ⟶ n), Jm r ≫ v n = v m)
    (hqι : ∀ C l, q C l ≫ D.map (ι (dg C)) = hm C)
    (hqv : ∀ C l, q C l ≫ D.map (v (dg C)) = lm l ≫ σ ≫ hm U)
    (hqr : ∀ {C C' : Q} (r : C ⟶ C') (l' : Po C'),
      q C (Pm r l') ≫ D.map (Jm (dgm r)) = lfm r ≫ q C' l') :
    Function.Bijective (fun s : { fam : ∀ C, Po C → Ko C //
        ∀ {C C' : Q} (r : C ⟶ C') (l' : Po C'), res r (fam C' l') = fam C (Pm r l') } =>
      pl (dg U) σ (rfl : σ ≫ hm U = σ ≫ hm U) (θ U (s.1 U p))) := by
  constructor
  · intro s₁ s₂ hs
    have hb0 : g ≫ lfm d₀ ≫ hm U = hm U := by rw [← Category.assoc, hg0, Category.id_comp]
    have hb1 : g ≫ lfm d₁ ≫ hm U = lm p ≫ σ ≫ hm U := by
      rw [← Category.assoc, hg1, Category.assoc]
    have hw0 : (g ≫ hm E) ≫ D.map (dgm d₀) = hm U := by rw [Category.assoc, hw, hb0]
    have hw1 : (g ≫ hm E) ≫ D.map (dgm d₁) = lm p ≫ σ ≫ hm U := by rw [Category.assoc, hw, hb1]
    have key : ∀ s : { fam : ∀ C, Po C → Ko C // ∀ {C C' : Q} (r : C ⟶ C') (l' : Po C'),
        res r (fam C' l') = fam C (Pm r l') },
        tr (dgm d₀) (g ≫ hm E) (hm U) hw0 (θ U (s.1 U p)) =
          tr (dgm d₁) (g ≫ hm E) _ hw1 (pl _ (lm p) rfl (pl _ σ rfl (θ U (s.1 U p)))) := by
      intro s
      have hres : res d₀ (s.1 U p) = res d₁ (s.1 U p) := by rw [s.2, s.2, hedge]
      have h := congrArg (fun z => pl _ g rfl (θ E z)) hres
      rw [hθr, hθr, ← htrT (dgm d₀) g _ _ _ _ _ rfl hb0 hw0,
        ← htrT (dgm d₁) g _ _ _ _ _ rfl hb1 hw1,
        pl_comp _ g (lfm d₀) (𝟙 _) rfl hb0 hg0 (Category.id_comp _), pl_id,
        pl_comp _ g (lfm d₁) (lm p ≫ σ) rfl hb1 hg1 (Category.assoc _ _ _)] at h
      rw [h, pl_comp _ (lm p) σ (lm p ≫ σ) rfl rfl rfl (Category.assoc _ _ _)]
    have hy : s₁.1 U p = s₂.1 U p := by
      apply (θ U).injective
      apply (htrb (dgm d₀) (g ≫ hm E) (hm U) hw0).injective
      rw [key s₁, key s₂]
      exact congrArg _ (congrArg _ hs)
    apply Subtype.ext
    funext C l
    obtain ⟨k, rfl⟩ := hfac C l
    rw [← s₁.2, ← s₂.2, hy]
  · intro z
    have hσι : (σ ≫ q U p) ≫ D.map (ι (dg U)) = σ ≫ hm U := by rw [Category.assoc, hqι]
    have hσp : σ ≫ lm p ≫ σ ≫ hm U = σ ≫ hm U := by rw [← Category.assoc, hσ, Category.id_comp]
    have hσv : (σ ≫ q U p) ≫ D.map (v (dg U)) = σ ≫ hm U := by rw [Category.assoc, hqv, hσp]
    obtain ⟨x, hx⟩ := (htrb (v (dg U)) (σ ≫ q U p) _ hσv).2 (tr (ι (dg U)) (σ ≫ q U p) _ hσι z)
    choose b hb using fun C l => (htrb (ι (dg C)) (q C l) _ (hqι C l)).2
      (tr (v (dg C)) (q C l) _ (hqv C l) (pl _ (lm l) rfl x))
    have hcompat : ∀ {C C' : Q} (r : C ⟶ C') (l' : Po C'),
        res r ((θ C').symm (b C' l')) = (θ C).symm (b C (Pm r l')) := by
      intro C C' r l'
      apply (θ C).injective
      rw [Equiv.apply_symm_apply, hθr, Equiv.apply_symm_apply]
      apply (htrb (ι (dg C)) (q C (Pm r l')) _ (hqι C _)).injective
      have hm' : (lfm r ≫ q C' l') ≫ D.map (ι (dg C')) = lfm r ≫ hm C' := by
        rw [Category.assoc, hqι]
      have hn : lfm r ≫ lm l' ≫ σ ≫ hm U = lm (Pm r l') ≫ σ ≫ hm U := by
        rw [← lm_map, Category.assoc]
      have hv : (lfm r ≫ q C' l') ≫ D.map (v (dg C')) = lm (Pm r l') ≫ σ ≫ hm U := by
        rw [Category.assoc, hqv, hn]
      have hx' : q C (Pm r l') ≫ D.map (ι (dg C) ≫ dgm r) = lfm r ≫ hm C' := by
        rw [D.map_comp, ← Category.assoc, hqι, hw]
      rw [hb, ← htrc (ι (dg C)) (dgm r) _ rfl _ _ _ (hqι C _) (hw r) hx',
        htrc (Jm (dgm r)) (ι (dg C')) _ (hJι (dgm r)) _ _ _ (hqr r l') hm' hx',
        htrT (ι (dg C')) (lfm r) (q C' l') _ (hqι C' l') _ _ rfl rfl hm', hb,
        ← htrT (v (dg C')) (lfm r) (q C' l') _ (hqv C' l') _ _ rfl hn hv,
        ← htrc (Jm (dgm r)) (v (dg C')) _ (hJv (dgm r)) _ _ _ (hqr r l') hv (hqv C _),
        pl_comp _ (lfm r) (lm l') (lm (Pm r l')) rfl hn (lm_map r l') rfl]
    refine ⟨⟨fun C l => (θ C).symm (b C l), fun r l' => hcompat r l'⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    apply (htrb (ι (dg U)) (σ ≫ q U p) _ hσι).injective
    rw [htrT (ι (dg U)) σ (q U p) _ (hqι U p) _ _ rfl rfl hσι, hb,
      ← htrT (v (dg U)) σ (q U p) _ (hqv U p) _ _ rfl hσp hσv,
      pl_comp _ σ (lm p) (𝟙 W) rfl hσp hσ (Category.id_comp _), pl_id]
    exact hx

end HodgeAtoms
