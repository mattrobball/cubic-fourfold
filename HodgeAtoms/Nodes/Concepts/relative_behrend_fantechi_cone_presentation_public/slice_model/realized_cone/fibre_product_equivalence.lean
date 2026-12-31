module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalent cospans have equivalent categorical pullbacks

Let `W ⥤ X` and `E ⥤ M` be functors with an equivalence `q : W ⥤ E` over a fully faithful functor
`g : X ⥤ M`. Base change along `U ⥤ X` and along `U ⥤ X ⥤ M` gives equivalent categories.
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

variable {W E X M U : Type*} [Category W] [Category E] [Category X] [Category M] [Category U]
  {pW : W ⥤ X} {π : E ⥤ M} {u' : U ⥤ X} {u : U ⥤ M} {q : W ⥤ E} {g : X ⥤ M}
  (o : q ⋙ π ≅ pW ⋙ g) (θ : u ≅ u' ⋙ g)
  (Λ : CategoricalPullback pW u' ⥤ CategoricalPullback π u)
  (i₁ : Λ ⋙ CategoricalPullback.π₁ π u ≅ CategoricalPullback.π₁ pW u' ⋙ q)
  (i₂ : Λ ⋙ CategoricalPullback.π₂ π u ≅ CategoricalPullback.π₂ pW u')

/-- The compatibility of a morphism with the structure isomorphisms of two categorical pullbacks
may be checked after an isomorphic change of the components. -/
private theorem square_of_components [g.Faithful] {d₁ d₂ e₁ e₂ : E} {x₁ x₂ : X} {v₁ v₂ t₁ t₂ : U}
    {ia : d₁ ⟶ e₁} {ib : d₂ ⟶ e₂} {φ₁ : d₁ ⟶ d₂} {f₁ : e₁ ⟶ e₂} (hq : ia ≫ f₁ = φ₁ ≫ ib)
    {oa : π.obj e₁ ⟶ g.obj x₁} {ob : π.obj e₂ ⟶ g.obj x₂} {r : x₁ ⟶ x₂}
    (ho : π.map f₁ ≫ ob = oa ≫ g.map r)
    {ta : g.obj (u'.obj v₁) ⟶ u.obj v₁} {tb : g.obj (u'.obj v₂) ⟶ u.obj v₂} {f₂ : v₁ ⟶ v₂}
    (hθ : g.map (u'.map f₂) ≫ tb = ta ≫ u.map f₂)
    {ja : t₁ ⟶ v₁} {jb : t₂ ⟶ v₂} {φ₂ : t₁ ⟶ t₂} (hu : ja ≫ f₂ = φ₂ ≫ jb)
    {la : π.obj d₁ ⟶ u.obj t₁} {lb : π.obj d₂ ⟶ u.obj t₂}
    (hφ : π.map φ₁ ≫ lb = la ≫ u.map φ₂)
    {ca : x₁ ⟶ u'.obj v₁} {cb : x₂ ⟶ u'.obj v₂}
    (ha : la ≫ u.map ja = π.map ia ≫ oa ≫ g.map ca ≫ ta)
    (hb : lb ≫ u.map jb = π.map ib ≫ ob ≫ g.map cb ≫ tb)
    (hia : IsIso ia) (hoa : IsIso oa) (htb : IsIso tb) : r ≫ cb = ca ≫ u'.map f₂ := by
  apply g.map_injective
  refine (cancel_mono tb).1 ((cancel_epi oa).1 ((cancel_epi (π.map ia)).1 ?_))
  calc π.map ia ≫ oa ≫ g.map (r ≫ cb) ≫ tb
      = π.map ia ≫ (oa ≫ g.map r) ≫ g.map cb ≫ tb := by simp only [Functor.map_comp, Category.assoc]
    _ = π.map (ia ≫ f₁) ≫ ob ≫ g.map cb ≫ tb := by
        rw [← ho]; simp only [Functor.map_comp, Category.assoc]
    _ = π.map φ₁ ≫ lb ≫ u.map jb := by
        rw [hq, hb]; simp only [Functor.map_comp, Category.assoc]
    _ = la ≫ u.map (φ₂ ≫ jb) := by
        rw [← Category.assoc, hφ]; simp only [Functor.map_comp, Category.assoc]
    _ = (la ≫ u.map ja) ≫ u.map f₂ := by
        rw [← hu]; simp only [Functor.map_comp, Category.assoc]
    _ = π.map ia ≫ oa ≫ g.map (ca ≫ u'.map f₂) ≫ tb := by
        rw [ha]; simp only [Functor.map_comp, Category.assoc]; rw [hθ]

/-- The structure isomorphism of the preimage chosen in the proof of essential surjectivity is
compatible with the given one. -/
private theorem compat_of_components {d e e' : E} (ia : d ⟶ e) (j : e ⟶ e') {m m' n : M}
    {oa : π.obj e ⟶ m} {oi : m ⟶ π.obj e} (hoi : oa ≫ oi = 𝟙 _) (y : π.obj e' ⟶ m')
    {t : m' ⟶ n} {ti : n ⟶ m'} (ht : t ≫ ti = 𝟙 _) :
    π.map (ia ≫ j) ≫ y = π.map ia ≫ oa ≫ (oi ≫ π.map j ≫ y ≫ t) ≫ ti := by
  simp only [Functor.map_comp, Category.assoc, ht, Category.comp_id]
  rw [← Category.assoc oa, hoi, Category.id_comp]

/-- A functor between categorical pullbacks which is `q` on the first and the identity on the
second component is faithful if `q` is. -/
theorem faithful_of_pullback_components [q.Faithful] (i₁ : Λ ⋙ CategoricalPullback.π₁ π u ≅
      CategoricalPullback.π₁ pW u' ⋙ q)
    (i₂ : Λ ⋙ CategoricalPullback.π₂ π u ≅ CategoricalPullback.π₂ pW u') : Λ.Faithful where
  map_injective {a b} f f' h := by
    refine CategoricalPullback.hom_ext (q.map_injective ?_) ?_
    · have h₁ := i₁.hom.naturality f
      have h₂ := i₁.hom.naturality f'
      simp only [Functor.comp_map, CategoricalPullback.π₁_map] at h₁ h₂
      refine (cancel_epi (i₁.hom.app a)).1 (h₁.symm.trans (Eq.trans ?_ h₂))
      rw [h]
    · have h₁ := i₂.hom.naturality f
      have h₂ := i₂.hom.naturality f'
      simp only [Functor.comp_map, CategoricalPullback.π₂_map] at h₁ h₂
      refine (cancel_epi (i₂.hom.app a)).1 (h₁.symm.trans (Eq.trans ?_ h₂))
      rw [h]

variable
  (hΛ : ∀ a, (Λ.obj a).iso.hom ≫ u.map (i₂.hom.app a) =
    π.map (i₁.hom.app a) ≫ o.hom.app a.fst ≫ g.map a.iso.hom ≫ θ.inv.app a.snd)

include hΛ

/-- Such a functor is full if `q` is full and `g` is faithful, provided it is compatible with the
structure isomorphisms. -/
theorem full_of_pullback_components [q.Full] [g.Faithful] : Λ.Full where
  map_surjective {a b} φ := by
    obtain ⟨f₁, hf₁⟩ := q.map_surjective (i₁.inv.app a ≫ φ.fst ≫ i₁.hom.app b)
    let f₂ : a.snd ⟶ b.snd := i₂.inv.app a ≫ φ.snd ≫ i₂.hom.app b
    have hq : i₁.hom.app a ≫ q.map f₁ = φ.fst ≫ i₁.hom.app b := by
      rw [hf₁]
      exact i₁.hom_inv_id_app_assoc a _
    have hu : i₂.hom.app a ≫ f₂ = φ.snd ≫ i₂.hom.app b := i₂.hom_inv_id_app_assoc a _
    have ho := o.hom.naturality f₁
    have hθ := θ.inv.naturality f₂
    simp only [Functor.comp_map] at ho hθ
    have hw : pW.map f₁ ≫ b.iso.hom = a.iso.hom ≫ u'.map f₂ :=
      square_of_components (π := π) (g := g) (u := u) (u' := u') (ia := i₁.hom.app a)
        (oa := o.hom.app a.fst) (tb := θ.inv.app b.snd) hq ho hθ hu φ.w (hΛ a) (hΛ b)
        inferInstance (NatIso.isIso_app_of_isIso o.hom a.fst)
        (NatIso.isIso_app_of_isIso θ.inv b.snd)
    refine ⟨⟨f₁, f₂, hw⟩, CategoricalPullback.hom_ext ?_ ?_⟩
    · have h₁ := i₁.hom.naturality (⟨f₁, f₂, hw⟩ : a ⟶ b)
      simp only [Functor.comp_map, CategoricalPullback.π₁_map] at h₁
      exact (cancel_mono (i₁.hom.app b)).1 (h₁.trans hq)
    · have h₁ := i₂.hom.naturality (⟨f₁, f₂, hw⟩ : a ⟶ b)
      simp only [Functor.comp_map, CategoricalPullback.π₂_map] at h₁
      exact (cancel_mono (i₂.hom.app b)).1 (h₁.trans hu)

/-- Such a functor is essentially surjective if `q` is and `g` is fully faithful. -/
theorem essSurj_of_pullback_components [q.EssSurj] [g.Full] [g.Faithful] : Λ.EssSurj where
  mem_essImage y := by
    let j : q.obj (q.objPreimage y.fst) ≅ y.fst := q.objObjPreimageIso y.fst
    let a : CategoricalPullback pW u' :=
      ⟨q.objPreimage y.fst, y.snd, g.preimageIso
        ((o.app (q.objPreimage y.fst)).symm ≪≫ π.mapIso j ≪≫ y.iso ≪≫ θ.app y.snd)⟩
    have ha : g.map a.iso.hom = o.inv.app (q.objPreimage y.fst) ≫ π.map j.hom ≫ y.iso.hom ≫
        θ.hom.app y.snd := g.map_preimage _
    refine ⟨a, ⟨CategoricalPullback.mkIso (i₁.app a ≪≫ j) (i₂.app a) ?_⟩⟩
    have h := hΛ a
    rw [ha] at h
    exact (compat_of_components (i₁.hom.app a) j.hom (o.hom_inv_id_app _) y.iso.hom
      (θ.hom_inv_id_app _)).trans h.symm

/-- A functor between categorical pullbacks which is an equivalence `q` on the first component and
the identity on the second, compatibly with the structure isomorphisms, is an equivalence. -/
theorem isEquivalence_of_pullback_components [q.IsEquivalence] [g.Full] [g.Faithful] :
    Λ.IsEquivalence where
  faithful := faithful_of_pullback_components Λ i₁ i₂
  full := full_of_pullback_components o θ Λ i₁ i₂ hΛ
  essSurj := essSurj_of_pullback_components o θ Λ i₁ i₂ hΛ

end HodgeAtoms.Stack
