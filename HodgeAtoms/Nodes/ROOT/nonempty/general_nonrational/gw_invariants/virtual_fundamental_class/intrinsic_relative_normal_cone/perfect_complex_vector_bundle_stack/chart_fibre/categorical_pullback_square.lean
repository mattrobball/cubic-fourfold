module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Functors into a categorical pullback

Two general lemmas about `CategoryTheory.Limits.CategoricalPullback`:

* `exists_equivalence_categoricalPullback`: a cospan with a cone over it, satisfying the two
  lifting properties of a 2-pullback square, gives an equivalence of categories into the
  categorical pullback, with second projection commuting with the right leg.
* `exists_equivalence_categoricalPullback_of_equivalences`: transport of a categorical pullback
  along equivalences of the two legs and of the base.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆ u₇ v₇

/-- The equivalence induced by a pullback cone takes each point to its specified triple over the second projection. -/
theorem exists_equivalence_categoricalPullback_marked
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {D : Type u₃} [Category.{v₃} D] {E : Type u₄} [Category.{v₄} E]
    {f : A ⥤ B} {g : D ⥤ B} (l : E ⥤ A) (r : E ⥤ D)
    (ε : l ⋙ f ≅ r ⋙ g)
    (full : ∀ (x y : E) (m : l.obj x ⟶ l.obj y) (n : r.obj x ⟶ r.obj y),
      f.map m ≫ ε.hom.app y = ε.hom.app x ≫ g.map n →
        ∃! h : x ⟶ y, l.map h = m ∧ r.map h = n)
    (ess : ∀ (a : A) (d : D) (ζ : f.obj a ≅ g.obj d),
      ∃ (x : E) (i : l.obj x ≅ a) (k : r.obj x ≅ d),
        f.map i.hom ≫ ζ.hom = ε.hom.app x ≫ g.map k.hom) :
    ∃ H : E ⥤ CategoricalPullback f g, H.IsEquivalence ∧
      ∃ p : H ⋙ CategoricalPullback.π₂ f g ≅ r,
        ∀ x, ∃ e : H.obj x ≅ ⟨l.obj x, r.obj x, ε.app x⟩, e.hom.snd = p.hom.app x := by
  let H : E ⥤ CategoricalPullback f g := {
    obj := fun x => ⟨l.obj x, r.obj x, ε.app x⟩
    map := fun {x y} h => ⟨l.map h, r.map h, ε.hom.naturality h⟩
    map_id := fun x => by
      apply CategoricalPullback.hom_ext
      · exact l.map_id x
      · exact r.map_id x
    map_comp := fun {x y z} h k => by
      apply CategoricalPullback.hom_ext
      · exact l.map_comp h k
      · exact r.map_comp h k }
  have hHfaith : H.Faithful := ⟨by
    intro x y h₁ h₂ h
    have hl : l.map h₁ = l.map h₂ := congrArg CategoricalPullback.Hom.fst h
    have hr : r.map h₁ = r.map h₂ := congrArg CategoricalPullback.Hom.snd h
    have hw' : f.map (l.map h₁) ≫ ε.hom.app y = ε.hom.app x ≫ g.map (r.map h₁) :=
      ε.hom.naturality h₁
    obtain ⟨h₀, ⟨h₀l, h₀r⟩, huniq⟩ := full x y (l.map h₁) (r.map h₁) hw'
    have e₁ : h₁ = h₀ := huniq h₁ ⟨rfl, rfl⟩
    have e₂ : h₂ = h₀ := huniq h₂ ⟨hl.symm, hr.symm⟩
    rw [e₁, e₂]⟩
  have hHfull : H.Full := ⟨by
    intro x y φ
    obtain ⟨h, ⟨hl, hr⟩, -⟩ := full x y φ.fst φ.snd φ.w
    exact ⟨h, CategoricalPullback.hom_ext hl hr⟩⟩
  have hHess : H.EssSurj := ⟨by
    rintro ⟨a, d, ζ⟩
    obtain ⟨x, i, k, hζ⟩ := ess a d ζ
    exact ⟨x, ⟨CategoricalPullback.mkIso i k hζ⟩⟩⟩
  have hHeq : H.IsEquivalence := ⟨hHfaith, hHfull, hHess⟩
  exact ⟨H, hHeq, Iso.refl r, fun x => ⟨Iso.refl _, rfl⟩⟩

/-- Given functors `f : A ⥤ B`, `g : D ⥤ B`, `l : E ⥤ A`, `r : E ⥤ D` and a natural isomorphism
`ε : l ⋙ f ≅ r ⋙ g`, if the induced cospan satisfies the uniqueness and existence lifting
conditions of a 2-pullback square, then the induced functor `H : E ⥤ CategoricalPullback f g`
is an equivalence and `H ⋙ CategoricalPullback.π₂ f g ≅ r`. -/
theorem exists_equivalence_categoricalPullback
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {D : Type u₃} [Category.{v₃} D] {E : Type u₄} [Category.{v₄} E]
    {f : A ⥤ B} {g : D ⥤ B} (l : E ⥤ A) (r : E ⥤ D)
    (ε : l ⋙ f ≅ r ⋙ g)
    (full : ∀ (x y : E) (m : l.obj x ⟶ l.obj y) (n : r.obj x ⟶ r.obj y),
      f.map m ≫ ε.hom.app y = ε.hom.app x ≫ g.map n →
        ∃! h : x ⟶ y, l.map h = m ∧ r.map h = n)
    (ess : ∀ (a : A) (d : D) (ζ : f.obj a ≅ g.obj d),
      ∃ (x : E) (i : l.obj x ≅ a) (k : r.obj x ≅ d),
        f.map i.hom ≫ ζ.hom = ε.hom.app x ≫ g.map k.hom) :
    ∃ H : E ⥤ CategoricalPullback f g, H.IsEquivalence ∧
      Nonempty (H ⋙ CategoricalPullback.π₂ f g ≅ r) := by
  obtain ⟨H, hH, p, _⟩ := exists_equivalence_categoricalPullback_marked l r ε full ess
  exact ⟨H, hH, ⟨p⟩⟩

/-- The equivalence of pullbacks preserves each triple with its gluing isomorphism transported by the two comparison cells. -/
theorem exists_equivalence_categoricalPullback_of_equivalences_marked
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {D : Type u₃} [Category.{v₃} D]
    {A' : Type u₅} [Category.{v₅} A'] {B' : Type u₆} [Category.{v₆} B']
    {D' : Type u₇} [Category.{v₇} D']
    (a : A ⥤ A') (d : D ⥤ D') (j : B ⥤ B')
    [a.IsEquivalence] [d.IsEquivalence] [j.IsEquivalence]
    {f : A ⥤ B} {g : D ⥤ B} (f' : A' ⥤ B') (g' : D' ⥤ B')
    (u : f ⋙ j ≅ a ⋙ f') (v : g ⋙ j ≅ d ⋙ g') :
    ∃ H : CategoricalPullback f g ⥤ CategoricalPullback f' g',
      H.IsEquivalence ∧
      ∃ p : H ⋙ CategoricalPullback.π₂ f' g' ≅ CategoricalPullback.π₂ f g ⋙ d,
        ∀ x, ∃ e : H.obj x ≅ ⟨a.obj x.fst, d.obj x.snd,
          (u.app x.fst).symm ≪≫ j.mapIso x.iso ≪≫ v.app x.snd⟩,
          e.hom.snd = p.hom.app x := by
  let l : CategoricalPullback f g ⥤ A' := CategoricalPullback.π₁ f g ⋙ a
  let r : CategoricalPullback f g ⥤ D' := CategoricalPullback.π₂ f g ⋙ d
  have hu : ∀ {x y : CategoricalPullback f g} (m : x.fst ⟶ y.fst),
      f'.map (a.map m) ≫ u.inv.app y.fst = u.inv.app x.fst ≫ j.map (f.map m) := by
    intro x y m
    have h1 := u.hom.naturality m
    simp only [Functor.comp_map] at h1
    have h2 := congrArg (· ≫ u.inv.app y.fst) h1
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h2
    have h4 := congrArg (u.inv.app x.fst ≫ ·) h2
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] at h4
    exact h4.symm
  have hv : ∀ {x y : CategoricalPullback f g} (p : x.snd ⟶ y.snd),
      j.map (g.map p) ≫ v.hom.app y.snd = v.hom.app x.snd ≫ g'.map (d.map p) := by
    intro x y p
    exact v.hom.naturality p
  have hεnat : ∀ {x y : CategoricalPullback f g} (h : x ⟶ y),
      f'.map (a.map h.fst) ≫ ((u.app y.fst).symm ≪≫ j.mapIso y.iso ≪≫ v.app y.snd).hom
        = ((u.app x.fst).symm ≪≫ j.mapIso x.iso ≪≫ v.app x.snd).hom ≫
          g'.map (d.map h.snd) := by
    intro x y h
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    calc f'.map (a.map h.fst) ≫ u.inv.app y.fst ≫ j.map y.iso.hom ≫ v.hom.app y.snd
        = u.inv.app x.fst ≫ j.map (f.map h.fst) ≫ j.map y.iso.hom ≫ v.hom.app y.snd := by
          have h0 := congrArg (· ≫ j.map y.iso.hom ≫ v.hom.app y.snd) (hu h.fst)
          simp only [Category.assoc] at h0
          exact h0
      _ = u.inv.app x.fst ≫ j.map (f.map h.fst ≫ y.iso.hom) ≫ v.hom.app y.snd := by
          rw [← Category.assoc (j.map (f.map h.fst)) (j.map y.iso.hom) (v.hom.app y.snd),
            ← Functor.map_comp j (f.map h.fst) y.iso.hom]
      _ = u.inv.app x.fst ≫ j.map (x.iso.hom ≫ g.map h.snd) ≫ v.hom.app y.snd := by
          rw [h.w]
      _ = u.inv.app x.fst ≫ j.map x.iso.hom ≫ j.map (g.map h.snd) ≫ v.hom.app y.snd := by
          rw [← Category.assoc (j.map x.iso.hom) (j.map (g.map h.snd)) (v.hom.app y.snd),
            ← Functor.map_comp j x.iso.hom (g.map h.snd)]
      _ = u.inv.app x.fst ≫ j.map x.iso.hom ≫ v.hom.app x.snd ≫ g'.map (d.map h.snd) := by
          rw [hv h.snd]
  let ε' : l ⋙ f' ≅ r ⋙ g' :=
    NatIso.ofComponents
      (fun x => (u.app x.fst).symm ≪≫ j.mapIso x.iso ≪≫ v.app x.snd)
      @hεnat
  have hfull : ∀ (x y : CategoricalPullback f g) (n : l.obj x ⟶ l.obj y)
      (s : r.obj x ⟶ r.obj y),
      f'.map n ≫ ε'.hom.app y = ε'.hom.app x ≫ g'.map s →
        ∃! h : x ⟶ y, l.map h = n ∧ r.map h = s := by
    intro x y n s hcond
    have cancel_left : ∀ {x y z : B'} (e : x ≅ y) {f g : y ⟶ z},
        e.hom ≫ f = e.hom ≫ g → f = g := by
      intro x y z e f g h
      calc f = e.inv ≫ e.hom ≫ f := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = e.inv ≫ e.hom ≫ g := by rw [h]
        _ = g := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have cancel_right : ∀ {x y z : B'} {f g : x ⟶ y} (e : y ≅ z),
        f ≫ e.hom = g ≫ e.hom → f = g := by
      intro x y z f g e h
      calc f = (f ≫ e.hom) ≫ e.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (g ≫ e.hom) ≫ e.inv := by rw [h]
        _ = g := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let m := a.preimage n
    let q := d.preimage s
    have hm : a.map m = n := a.map_preimage n
    have hq : d.map q = s := d.map_preimage s
    rw [← hm, ← hq] at hcond
    have hεexp : ∀ (t : CategoricalPullback f g), ε'.hom.app t
        = u.inv.app t.fst ≫ j.map t.iso.hom ≫ v.hom.app t.snd := fun t => rfl
    rw [hεexp y, hεexp x] at hcond
    have hcond2 : u.inv.app x.fst ≫ j.map (f.map m) ≫ j.map y.iso.hom ≫ v.hom.app y.snd
        = u.inv.app x.fst ≫ j.map x.iso.hom ≫ j.map (g.map q) ≫ v.hom.app y.snd := by
      have step1 : f'.map (a.map m) ≫ u.inv.app y.fst ≫ j.map y.iso.hom ≫ v.hom.app y.snd
          = u.inv.app x.fst ≫ j.map (f.map m) ≫ j.map y.iso.hom ≫ v.hom.app y.snd := by
        have h0 := congrArg (· ≫ j.map y.iso.hom ≫ v.hom.app y.snd) (hu m)
        simp only [Category.assoc] at h0
        exact h0
      have step2 : u.inv.app x.fst ≫ j.map x.iso.hom ≫ v.hom.app x.snd ≫ g'.map (d.map q)
          = u.inv.app x.fst ≫ j.map x.iso.hom ≫ j.map (g.map q) ≫ v.hom.app y.snd :=
        congrArg (fun t => u.inv.app x.fst ≫ j.map x.iso.hom ≫ t) ((hv q).symm)
      rw [← step1]
      rw [← step2]
      exact hcond.trans ((Category.assoc _ _ _).trans
        (congrArg (u.inv.app x.fst ≫ ·) (Category.assoc _ _ _)))
    have h5 : j.map (f.map m) ≫ j.map y.iso.hom ≫ v.hom.app y.snd
        = j.map x.iso.hom ≫ j.map (g.map q) ≫ v.hom.app y.snd :=
      cancel_left (u.app x.fst).symm hcond2
    have h5l : (j.map (f.map m) ≫ j.map y.iso.hom) ≫ v.hom.app y.snd
        = (j.map x.iso.hom ≫ j.map (g.map q)) ≫ v.hom.app y.snd := by
      trans j.map (f.map m) ≫ j.map y.iso.hom ≫ v.hom.app y.snd
      · exact Category.assoc _ _ _
      · trans j.map x.iso.hom ≫ j.map (g.map q) ≫ v.hom.app y.snd
        · exact h5
        · exact (Category.assoc _ _ _).symm
    have h6 : j.map (f.map m) ≫ j.map y.iso.hom = j.map x.iso.hom ≫ j.map (g.map q) :=
      cancel_right (v.app y.snd) h5l
    have hw : f.map m ≫ y.iso.hom = x.iso.hom ≫ g.map q := by
      have h6' : j.map (f.map m ≫ y.iso.hom) = j.map (x.iso.hom ≫ g.map q) := by
        rw [Functor.map_comp j (f.map m) y.iso.hom, Functor.map_comp j x.iso.hom (g.map q)]
        exact h6
      exact j.map_injective h6'
    refine ⟨⟨m, q, hw⟩, ⟨hm, hq⟩, ?_⟩
    rintro ⟨m', q', hw'⟩ ⟨h1, h2⟩
    have hm' : a.map m' = n := h1
    have hq' : d.map q' = s := h2
    have hmq : m' = m := a.map_injective (hm'.trans hm.symm)
    have hqq : q' = q := d.map_injective (hq'.trans hq.symm)
    subst hmq
    subst hqq
    rfl
  have hess : ∀ (y : A') (z : D') (ζ : f'.obj y ≅ g'.obj z),
      ∃ (x : CategoricalPullback f g) (i : l.obj x ≅ y) (k : r.obj x ≅ z),
        f'.map i.hom ≫ ζ.hom = ε'.hom.app x ≫ g'.map k.hom := by
    intro y z ζ
    let Y := a.objPreimage y
    let Z := d.objPreimage z
    let e1 := a.objObjPreimageIso y
    let e2 := d.objObjPreimageIso z
    let glue : j.obj (f.obj Y) ≅ j.obj (g.obj Z) :=
      u.app Y ≪≫ f'.mapIso e1 ≪≫ ζ ≪≫ (g'.mapIso e2).symm ≪≫ (v.app Z).symm
    refine ⟨⟨Y, Z, j.preimageIso glue⟩, e1, e2, ?_⟩
    have hpre : j.map (j.preimageIso glue).hom = glue.hom := by
      rw [Functor.preimageIso_hom, Functor.map_preimage]
    have hgoal : ε'.hom.app (⟨Y, Z, j.preimageIso glue⟩ : CategoricalPullback f g)
        = u.inv.app Y ≫ j.map (j.preimageIso glue).hom ≫ v.hom.app Z := rfl
    have hexp : glue.hom
        = u.hom.app Y ≫ f'.map e1.hom ≫ ζ.hom ≫ g'.map e2.inv ≫ v.inv.app Z := by
      simp only [glue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        Iso.app_hom, Iso.app_inv]
    have hEH : g'.map e2.inv ≫ g'.map e2.hom = 𝟙 (g'.obj z) := by
      rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
    have key : u.inv.app Y ≫ glue.hom ≫ v.hom.app Z ≫ g'.map e2.hom
        = f'.map e1.hom ≫ ζ.hom := by
      rw [hexp]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc, hEH, Category.comp_id]
    have hR : (u.inv.app Y ≫ glue.hom ≫ v.hom.app Z) ≫ g'.map e2.hom
        = u.inv.app Y ≫ glue.hom ≫ v.hom.app Z ≫ g'.map e2.hom := by
      calc (u.inv.app Y ≫ glue.hom ≫ v.hom.app Z) ≫ g'.map e2.hom
          = (u.inv.app Y ≫ (glue.hom ≫ v.hom.app Z)) ≫ g'.map e2.hom := rfl
        _ = u.inv.app Y ≫ ((glue.hom ≫ v.hom.app Z) ≫ g'.map e2.hom) :=
            Category.assoc (u.inv.app Y) (glue.hom ≫ v.hom.app Z) (g'.map e2.hom)
        _ = u.inv.app Y ≫ (glue.hom ≫ v.hom.app Z ≫ g'.map e2.hom) :=
            congrArg (fun t => u.inv.app Y ≫ t)
              (Category.assoc (glue.hom) (v.hom.app Z) (g'.map e2.hom))
        _ = u.inv.app Y ≫ glue.hom ≫ v.hom.app Z ≫ g'.map e2.hom := rfl
    have hEq : (u.inv.app Y ≫ glue.hom ≫ v.hom.app Z) ≫ g'.map e2.hom
        = ε'.hom.app (⟨Y, Z, j.preimageIso glue⟩ : CategoricalPullback f g) ≫ g'.map e2.hom := by
      rw [hgoal, hpre]
      rfl
    exact (key.symm.trans hR.symm).trans hEq
  exact exists_equivalence_categoricalPullback_marked l r ε' hfull hess

/-- Transport of a categorical pullback along equivalences `a : A ⥤ A'`, `d : D ⥤ D'`,
`j : B ⥤ B'` with natural isomorphisms `u : f ⋙ j ≅ a ⋙ f'` and `v : g ⋙ j ≅ d ⋙ g'`:
the pullback of `f, g` is equivalent to the pullback of `f', g'`, compatibly with the second
projection and `d`. -/
theorem exists_equivalence_categoricalPullback_of_equivalences
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {D : Type u₃} [Category.{v₃} D]
    {A' : Type u₅} [Category.{v₅} A'] {B' : Type u₆} [Category.{v₆} B']
    {D' : Type u₇} [Category.{v₇} D']
    (a : A ⥤ A') (d : D ⥤ D') (j : B ⥤ B')
    [a.IsEquivalence] [d.IsEquivalence] [j.IsEquivalence]
    {f : A ⥤ B} {g : D ⥤ B} (f' : A' ⥤ B') (g' : D' ⥤ B')
    (u : f ⋙ j ≅ a ⋙ f') (v : g ⋙ j ≅ d ⋙ g') :
    ∃ H : CategoricalPullback f g ⥤ CategoricalPullback f' g',
      H.IsEquivalence ∧
      Nonempty (H ⋙ CategoricalPullback.π₂ f' g' ≅
        CategoricalPullback.π₂ f g ⋙ d) := by
  obtain ⟨H, hH, p, _⟩ := exists_equivalence_categoricalPullback_of_equivalences_marked a d j f' g' u v
  exact ⟨H, hH, ⟨p⟩⟩

end HodgeAtoms
