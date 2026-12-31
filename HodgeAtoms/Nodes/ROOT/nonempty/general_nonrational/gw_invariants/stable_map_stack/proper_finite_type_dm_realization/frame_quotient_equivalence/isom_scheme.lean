module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Over.Basic

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

/-- Given a stack in groupoids `F` over `S0`, an object `u` over a `G`-scheme `P` whose
isomorphisms between pullbacks are exactly the translations by `G`, and an object `ξ` over `S`
which is Zariski locally a pullback of `u`, the isomorphisms from pullbacks of `u` to pullbacks of
`ξ` are represented by a scheme `E`, and `E ⟶ S` is flat, surjective and locally of finite
presentation. -/
@[blueprint "HodgeAtoms.Stack.isomScheme_exists"]
theorem isomScheme_exists {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G] [ModObj G P]
    [Smooth G.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsPrestack (Scheme.fppfTopology.over S0)]
    (u : F.obj ⟨op P⟩)
    (θ : ∀ (T : Over S0) (p q : T ⟶ P) (g : T ⟶ G), g • q = p →
      ((F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u))
    (hθnat : ∀ (T T' : Over S0) (a : T' ⟶ T) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (h' : (a ≫ g) • (a ≫ q) = a ≫ p),
      pullHom (θ T p q g h) a (a ≫ p) (a ≫ q) = θ T' (a ≫ p) (a ≫ q) (a ≫ g) h')
    (hθ : ∀ (T : Over S0) (p q : T ⟶ P)
      (φ : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u),
      ∃! g : T ⟶ G, ∃ h : g • q = p, θ T p q g h = φ)
    (S : Over S0) (ξ : F.obj ⟨op S⟩)
    (hloc : ∀ x : S.left, ∃ U : S.left.Opens, x ∈ U ∧ ∃ p : Over.mk (U.ι ≫ S.hom) ⟶ P,
      Nonempty ((F.map p.op.toLoc).toFunctor.obj u ≅
        (F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ)) :
    ∃ (E : Over S0) (π : E ⟶ S) (e : E ⟶ P)
      (α : (F.map e.op.toLoc).toFunctor.obj u ⟶ (F.map π.op.toLoc).toFunctor.obj ξ),
      (∀ (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
          (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ),
          ∃! l : T ⟶ E, ∃ (h1 : l ≫ π = t) (h2 : l ≫ e = p), pullHom α l p t h2 h1 = β) ∧
        Flat π.left ∧ Surjective π.left ∧ LocallyOfFinitePresentation π.left := by
  -- the presheaf of triples `(t, p, β)`, written as pairs over `P ⊗ S`
  let M : F.obj ⟨op (P ⊗ S)⟩ := (F.map (fst P S).op.toLoc).toFunctor.obj u
  let N : F.obj ⟨op (P ⊗ S)⟩ := (F.map (snd P S).op.toLoc).toFunctor.obj ξ
  let H := F.presheafHom M N
  let Φ : (Over S0)ᵒᵖ ⥤ Type u := Over.sigmaPresheaf H
  let c (T : Over S0) (w : T ⟶ P ⊗ S) (p : T ⟶ P) (t : T ⟶ S) (hp : w ≫ fst P S = p)
      (ht : w ≫ snd P S = t) : H.obj (op (Over.mk w)) ≃
      ((F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ) :=
    Iso.homCongr
      ((Cat.Hom.toNatIso (F.mapComp' (fst P S).op.toLoc w.op.toLoc p.op.toLoc
        (by subst hp; rfl))).app u).symm
      ((Cat.Hom.toNatIso (F.mapComp' (snd P S).op.toLoc w.op.toLoc t.op.toLoc
        (by subst ht; rfl))).app ξ).symm
  let el (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ) :
      Φ.obj (op T) :=
    ⟨lift p t, (c T (lift p t) p t (lift_fst _ _) (lift_snd _ _)).symm β⟩
  have c_map : ∀ (T T' : Over S0) (a : T' ⟶ T) (w : T ⟶ P ⊗ S) (p : T ⟶ P) (t : T ⟶ S)
      (hp : w ≫ fst P S = p) (ht : w ≫ snd P S = t) (β : H.obj (op (Over.mk w)))
      (p' : T' ⟶ P) (t' : T' ⟶ S) (hp' : a ≫ p = p') (ht' : a ≫ t = t'),
      pullHom (c T w p t hp ht β) a p' t' hp' ht' =
        c T' (a ≫ w) p' t' (by rw [Category.assoc, hp, hp']) (by rw [Category.assoc, ht, ht'])
          (H.map (Over.homMk a rfl : Over.mk (a ≫ w) ⟶ Over.mk w).op β) := by
    intro T T' a w p t hp ht β p' t' hp' ht'
    have h1 : (fst P S).op.toLoc ≫ w.op.toLoc = p.op.toLoc := by subst hp; rfl
    have h2 : (snd P S).op.toLoc ≫ w.op.toLoc = t.op.toLoc := by subst ht; rfl
    have h3 : (fst P S).op.toLoc ≫ (a ≫ w).op.toLoc = p'.op.toLoc := by
      rw [← hp', ← hp, ← Category.assoc]; rfl
    have h4 : (snd P S).op.toLoc ≫ (a ≫ w).op.toLoc = t'.op.toLoc := by
      rw [← ht', ← ht, ← Category.assoc]; rfl
    change pullHom ((F.mapComp' (fst P S).op.toLoc w.op.toLoc p.op.toLoc h1).hom.toNatTrans.app u ≫
        β ≫ (F.mapComp' (snd P S).op.toLoc w.op.toLoc t.op.toLoc h2).inv.toNatTrans.app ξ)
          a p' t' hp' ht' =
      (F.mapComp' (fst P S).op.toLoc (a ≫ w).op.toLoc p'.op.toLoc h3).hom.toNatTrans.app u ≫
        pullHom β a (a ≫ w) (a ≫ w) ≫
          (F.mapComp' (snd P S).op.toLoc (a ≫ w).op.toLoc t'.op.toLoc h4).inv.toNatTrans.app ξ
    rw [Pseudofunctor.pullHom_comp _ _ a p' (a ≫ w) t' hp' rfl ht',
      Pseudofunctor.pullHom_comp _ _ a (a ≫ w) (a ≫ w) t' rfl rfl ht',
      Pseudofunctor.pullHom_mapComp'_hom (F := F) (fst P S) u w p hp a (a ≫ w) p' rfl hp',
      Pseudofunctor.pullHom_mapComp'_inv (F := F) (snd P S) ξ w t ht a (a ≫ w) t' rfl ht']
  have el_map : ∀ (T T' : Over S0) (a : T' ⟶ T) (t : T ⟶ S) (p : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ),
      Φ.map a.op (el T t p β) = el T' (a ≫ t) (a ≫ p) (pullHom β a (a ≫ p) (a ≫ t)) := by
    intro T T' a t p β
    have key : ∀ (w w' : T' ⟶ P ⊗ S) (hw : w = w') (σ : H.obj (op (Over.mk w)))
        (σ' : H.obj (op (Over.mk w'))) (p₀ : T' ⟶ P) (t₀ : T' ⟶ S)
        (h1 : w ≫ fst P S = p₀) (h2 : w ≫ snd P S = t₀)
        (h1' : w' ≫ fst P S = p₀) (h2' : w' ≫ snd P S = t₀),
        c T' w p₀ t₀ h1 h2 σ = c T' w' p₀ t₀ h1' h2' σ' →
          (⟨w, σ⟩ : Φ.obj (op T')) = ⟨w', σ'⟩ := by
      intro w w' hw σ σ' p₀ t₀ h1 h2 h1' h2' h
      subst hw
      rw [(c T' w p₀ t₀ h1 h2).injective h]
    refine key (a ≫ lift p t) (lift (a ≫ p) (a ≫ t)) (comp_lift _ _ _) _ _ (a ≫ p) (a ≫ t)
      (by simp) (by simp) (lift_fst _ _) (lift_snd _ _) ?_
    rw [Equiv.apply_symm_apply]
    refine (c_map T T' a (lift p t) p t (lift_fst _ _) (lift_snd _ _) _ _ _ rfl rfl).symm.trans ?_
    rw [Equiv.apply_symm_apply]
  have el_eq : ∀ (T : Over S0) (t t' : T ⟶ S) (p p' : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ)
      (β' : (F.map p'.op.toLoc).toFunctor.obj u ⟶ (F.map t'.op.toLoc).toFunctor.obj ξ),
      el T t p β = el T t' p' β' ↔ ∃ (ht : t = t') (hp : p = p'),
        pullHom β (𝟙 T) p' t' (by rw [Category.id_comp, hp])
          (by rw [Category.id_comp, ht]) = β' := by
    intro T t t' p p' β β'
    constructor
    · intro h
      have hw : lift p t = lift p' t' := congrArg Sigma.fst h
      have hp : p = p' := by simpa using congrArg (fun w => w ≫ fst P S) hw
      have ht : t = t' := by simpa using congrArg (fun w => w ≫ snd P S) hw
      subst hp ht
      refine ⟨rfl, rfl, ?_⟩
      rw [pullHom_id]
      have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      exact (c T (lift p t) p t (lift_fst _ _) (lift_snd _ _)).symm.injective h'
    · rintro ⟨ht, hp, h⟩
      subst ht hp
      rw [pullHom_id] at h
      rw [h]
  have el_surj : ∀ (T : Over S0) (x : Φ.obj (op T)), ∃ t p β, x = el T t p β := by
    rintro T ⟨w, σ⟩
    refine ⟨w ≫ snd P S, w ≫ fst P S, c T w _ _ rfl rfl σ, ?_⟩
    have key : ∀ (w' : T ⟶ P ⊗ S) (hw : w = w') (h1 : w' ≫ fst P S = w ≫ fst P S)
        (h2 : w' ≫ snd P S = w ≫ snd P S),
        (⟨w, σ⟩ : Φ.obj (op T)) =
          ⟨w', (c T w' _ _ h1 h2).symm (c T w _ _ rfl rfl σ)⟩ := by
      intro w' hw h1 h2
      subst hw
      rw [Equiv.symm_apply_apply]
    exact key _ (by simp) (lift_fst _ _) (lift_snd _ _)
  -- the Zariski sheaf condition
  have hP : Presheaf.IsSheaf (Scheme.zariskiTopology.over S0) Φ := by
    have h1 : Presheaf.IsSheaf ((Scheme.fppfTopology.over S0).over (P ⊗ S)) H :=
      Pseudofunctor.IsPrestack.isSheaf (Scheme.fppfTopology.over S0) M N
    rw [isSheaf_iff_isSheaf_of_type] at h1 ⊢
    have h2 : Presieve.IsSheaf ((Scheme.zariskiTopology.over S0).over (P ⊗ S)) H :=
      Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono
        (GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology S0) (P ⊗ S)) h1
    exact (Over.isSheaf_over_iff_isSheaf_sigmaPresheaf (P := H) (Scheme.zariskiTopology.over S0)
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).1 h2
  -- the charts `G ⊗ U`
  let I := {U : S.left.Opens // ∃ p : Over.mk (U.ι ≫ S.hom) ⟶ P,
    Nonempty ((F.map p.op.toLoc).toFunctor.obj u ≅
      (F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ)}
  let V (i : I) : Over S0 := Over.mk (i.1.ι ≫ S.hom)
  let j (i : I) : V i ⟶ S := Over.homMk i.1.ι
  choose pU hβU using fun i : I => i.2
  let βU (i : I) := Classical.choice (hβU i)
  have hj : ∀ i, Mono (j i) := fun i =>
    have : Mono (j i).left := inferInstanceAs (Mono i.1.ι)
    Over.mono_of_mono_left _
  let chart (i : I) : Φ.obj (op (G ⊗ V i)) :=
    el _ (snd G (V i) ≫ j i) (fst G (V i) • (snd G (V i) ≫ pU i))
      (θ _ _ (snd G (V i) ≫ pU i) (fst G (V i)) rfl ≫
        pullHom (βU i).hom (snd G (V i)) (snd G (V i) ≫ pU i) (snd G (V i) ≫ j i))
  have chart_map : ∀ (i : I) (T : Over S0) (g : T ⟶ G) (y : T ⟶ V i) (p : T ⟶ P) (t : T ⟶ S)
      (hp : g • (y ≫ pU i) = p) (ht : y ≫ j i = t),
      Φ.map (lift g y).op (chart i) =
        el T t p (θ T p (y ≫ pU i) g hp ≫ pullHom (βU i).hom y (y ≫ pU i) t rfl ht) := by
    intro i T g y p t hp ht
    refine (el_map _ _ _ _ _ _).trans ?_
    have e1 : lift g y ≫ snd G (V i) = y := lift_snd _ _
    have e2 : lift g y ≫ fst G (V i) = g := lift_fst _ _
    have key : ∀ (g' : T ⟶ G) (y' : T ⟶ V i) (_ : g' = g) (_ : y' = y) (p' : T ⟶ P)
        (t' : T ⟶ S) (hp' : g' • (y' ≫ pU i) = p') (ht' : y' ≫ j i = t')
        (_ : p' = p) (_ : t' = t),
        el T t' p' (θ T p' (y' ≫ pU i) g' hp' ≫
            pullHom (βU i).hom y' (y' ≫ pU i) t' rfl ht') =
          el T t p (θ T p (y ≫ pU i) g hp ≫ pullHom (βU i).hom y (y ≫ pU i) t rfl ht) := by
      intro g' y' hg hy p' t' hp' ht' hpp htt
      subst hg hy hpp htt
      rfl
    have hp0 : (lift g y ≫ fst G (V i)) • ((lift g y ≫ snd G (V i)) ≫ pU i) =
        lift g y ≫ (fst G (V i) • (snd G (V i) ≫ pU i)) := by
      rw [ModObj.comp_smul, Category.assoc]
    have ht0 : (lift g y ≫ snd G (V i)) ≫ j i = lift g y ≫ (snd G (V i) ≫ j i) :=
      Category.assoc _ _ _
    refine Eq.trans ?_ (key _ _ e2 e1 _ _ hp0 ht0 (by rw [← hp0, e2, e1, hp])
      (by rw [← ht0, e1, ht]))
    congr 1
    rw [Pseudofunctor.pullHom_comp _ _ (lift g y) _
        ((lift g y ≫ snd G (V i)) ≫ pU i) _ rfl (by rw [Category.assoc]) rfl,
      pullHom_pullHom _ _ _ _ _ ((lift g y ≫ snd G (V i)) ≫ pU i)
        (lift g y ≫ (snd G (V i) ≫ j i)) _ _ (by rw [Category.assoc]) rfl]
    congr 1
    have hn : ∀ (r : G ⊗ V i ⟶ P) (hr : fst G (V i) • (snd G (V i) ≫ pU i) = r)
        (a : T ⟶ G ⊗ V i) (p₁ q₁ : T ⟶ P) (hp₁ : a ≫ r = p₁)
        (hq₁ : a ≫ (snd G (V i) ≫ pU i) = q₁) (h₂ : (a ≫ fst G (V i)) • q₁ = p₁),
        pullHom (θ _ r (snd G (V i) ≫ pU i) (fst G (V i)) hr) a p₁ q₁ hp₁ hq₁ =
          θ T p₁ q₁ (a ≫ fst G (V i)) h₂ := by
      intro r hr a p₁ q₁ hp₁ hq₁ h₂
      subst hp₁ hq₁
      exact hθnat _ _ _ _ _ _ _ _
    rw [hn _ rfl (lift g y) _ _ rfl (Category.assoc _ _ _).symm hp0]
  -- the open criterion
  have chart_open : ∀ (i : I) (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ)
      (W : Over S0) (a : W ⟶ T),
      (∃ b : W ⟶ G ⊗ V i, Φ.map a.op (el T t p β) = Φ.map b.op (chart i)) ↔
        Set.range a.left ⊆ (t.left ⁻¹ᵁ i.1 : Set T.left) := by
    intro i T t p β W a
    have hmem : ∀ y : W ⟶ V i, y ≫ j i = a ≫ t →
        Set.range a.left ⊆ (t.left ⁻¹ᵁ i.1 : Set T.left) := by
      rintro y hy z ⟨w, rfl⟩
      have h : (y.left ≫ i.1.ι) w = (a.left ≫ t.left) w :=
        congrArg (fun f : W ⟶ S => f.left w) hy
      have h' : (y.left ≫ i.1.ι) w ∈ i.1 := (y.left w).2
      rw [h] at h'
      exact h'
    constructor
    · rintro ⟨b, hb⟩
      have hb' : b = lift (b ≫ fst _ _) (b ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      rw [hb', chart_map i W _ _ _ _ rfl rfl, el_map] at hb
      obtain ⟨ht, -, -⟩ := (el_eq _ _ _ _ _ _ _).1 hb
      exact hmem _ ht.symm
    · intro ha
      have hr : Set.range (a ≫ t).left ⊆ Set.range i.1.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨w, rfl⟩
        exact ha ⟨w, rfl⟩
      let y0 := IsOpenImmersion.lift i.1.ι (a ≫ t).left hr
      have hy0 : y0 ≫ i.1.ι = (a ≫ t).left := IsOpenImmersion.lift_fac _ _ _
      let y : W ⟶ V i := Over.homMk y0 (by
        change y0 ≫ i.1.ι ≫ S.hom = W.hom
        rw [reassoc_of% hy0]
        exact Over.w (a ≫ t))
      have hy : y ≫ j i = a ≫ t := by
        ext1
        exact hy0
      let β' := pullHom β a (a ≫ p) (a ≫ t)
      let σ := pullHom (βU i).hom y (y ≫ pU i) (a ≫ t) rfl hy
      have : IsGroupoid (F.obj ⟨op W⟩) := hG (op W)
      obtain ⟨g, ⟨hg, hθg⟩, -⟩ := hθ W (a ≫ p) (y ≫ pU i) (β' ≫ inv σ)
      refine ⟨lift g y, ?_⟩
      rw [el_map, chart_map i W g y (a ≫ p) (a ≫ t) hg hy]
      congr 1
      change β' = θ W (a ≫ p) (y ≫ pU i) g hg ≫ σ
      rw [hθg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hinj : ∀ (i : I) {T : Over S0} (a b : T ⟶ G ⊗ V i),
      Φ.map a.op (chart i) = Φ.map b.op (chart i) → a = b := by
    intro i T a b h
    have hab : ∀ a : T ⟶ G ⊗ V i, a = lift (a ≫ fst _ _) (a ≫ snd _ _) := fun a => by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hab a, hab b] at h ⊢
    generalize a ≫ fst _ _ = g at h ⊢
    generalize a ≫ snd _ _ = y at h ⊢
    generalize b ≫ fst _ _ = g' at h ⊢
    generalize b ≫ snd _ _ = y' at h ⊢
    rw [chart_map i T g y _ _ rfl rfl, chart_map i T g' y' _ _ rfl rfl] at h
    obtain ⟨ht, hp, hβ⟩ := (el_eq _ _ _ _ _ _ _).1 h
    have hy : y = y' := by
      have := hj i
      exact (cancel_mono (j i)).1 ht
    subst hy
    have key : ∀ (p p' : T ⟶ P) (hp : p = p') (h1 : g • (y ≫ pU i) = p)
        (h2 : g' • (y ≫ pU i) = p'),
        pullHom (θ T p (y ≫ pU i) g h1 ≫
            pullHom (βU i).hom y (y ≫ pU i) (y ≫ j i)) (𝟙 T) p' (y ≫ j i)
            (by rw [Category.id_comp, hp]) (by simp) =
          θ T p' (y ≫ pU i) g' h2 ≫ pullHom (βU i).hom y (y ≫ pU i) (y ≫ j i) → g = g' := by
      intro p p' hp h1 h2 hβ
      subst hp
      rw [pullHom_id] at hβ
      have : IsGroupoid (F.obj ⟨op T⟩) := hG (op T)
      have h3 := (cancel_mono _).1 hβ
      exact (hθ T p (y ≫ pU i) (θ T p (y ≫ pU i) g h1)).unique ⟨h1, rfl⟩ ⟨h2, h3.symm⟩
    rw [key _ _ hp rfl rfl hβ]
  have hrep : Φ.IsRepresentable := by
    refine Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over (S := S0) (P := Φ) hP
      (fun i : I => G ⊗ V i) chart hinj (fun i T x => ?_) (fun T x z => ?_)
    · obtain ⟨t, p, β, rfl⟩ := el_surj T x
      exact ⟨t.left ⁻¹ᵁ i.1, fun W a => chart_open i T t p β W a⟩
    · obtain ⟨t, p, β, rfl⟩ := el_surj T x
      obtain ⟨U, hU, hp⟩ := hloc (t.left z)
      let i : I := ⟨U, hp⟩
      let O : T.left.Opens := t.left ⁻¹ᵁ U
      let W : Over S0 := Over.mk (O.ι ≫ T.hom)
      let a : W ⟶ T := Over.homMk O.ι
      have ha : Set.range a.left = (O : Set T.left) := Scheme.Opens.range_ι O
      obtain ⟨b, hb⟩ := (chart_open i T t p β W a).2 (le_of_eq ha)
      exact ⟨i, W, a, b, by rw [ha]; exact hU, hb⟩
  obtain ⟨E, ⟨rep⟩⟩ := hrep
  obtain ⟨π, e, α, huniv⟩ := el_surj E (rep.homEquiv (𝟙 E))
  have hhom : ∀ (T : Over S0) (l : T ⟶ E),
      rep.homEquiv l = el T (l ≫ π) (l ≫ e) (pullHom α l (l ≫ e) (l ≫ π)) := by
    intro T l
    rw [rep.homEquiv_eq, huniv, el_map]
  have huniversal : ∀ (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ)
      (l : T ⟶ E), (∃ (h1 : l ≫ π = t) (h2 : l ≫ e = p), pullHom α l p t h2 h1 = β) ↔
        rep.homEquiv l = el T t p β := by
    intro T t p β l
    rw [hhom, el_eq]
    constructor
    · rintro ⟨h1, h2, h⟩
      refine ⟨h1, h2, ?_⟩
      rw [pullHom_pullHom _ _ _ _ _ p t _ _ (by rw [Category.id_comp, h2])
        (by rw [Category.id_comp, h1])]
      simpa only [Category.id_comp] using h
    · rintro ⟨h1, h2, h⟩
      refine ⟨h1, h2, ?_⟩
      rw [pullHom_pullHom _ _ _ _ _ p t _ _ (by rw [Category.id_comp, h2])
        (by rw [Category.id_comp, h1])] at h
      simpa only [Category.id_comp] using h
  have huniq : ∀ (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
      (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ),
      ∃! l : T ⟶ E, ∃ (h1 : l ≫ π = t) (h2 : l ≫ e = p), pullHom α l p t h2 h1 = β := by
    intro T t p β
    refine ⟨rep.homEquiv.symm (el T t p β), ?_, fun l hl => ?_⟩
    · exact (huniversal _ _ _ _ _).2 (Equiv.apply_symm_apply _ _)
    · rw [← (huniversal _ _ _ _ _).1 hl, Equiv.symm_apply_apply]
  -- the local triviality of `π`
  have hpb : ∀ i : I, ∃ φ : G ⊗ V i ⟶ E, IsPullback φ (snd G (V i)) π (j i) := by
    intro i
    let φ : G ⊗ V i ⟶ E := rep.homEquiv.symm (chart i)
    have hφ : rep.homEquiv φ = chart i := Equiv.apply_symm_apply _ _
    have hφl : ∀ (T : Over S0) (a : T ⟶ G ⊗ V i),
        rep.homEquiv (a ≫ φ) = Φ.map a.op (chart i) := fun T a => by
      rw [rep.homEquiv_comp, hφ]
    have hw : φ ≫ π = snd G (V i) ≫ j i := by
      have h := (hhom _ φ).symm.trans hφ
      exact ((el_eq _ _ _ _ _ _ _).1 h).1
    have huni : ∀ (T : Over S0) (a : T ⟶ E) (b : T ⟶ V i), a ≫ π = b ≫ j i →
        ∃! l : T ⟶ G ⊗ V i, l ≫ φ = a ∧ l ≫ snd G (V i) = b := by
      intro T a b hab
      have hr : Set.range (𝟙 T : T ⟶ T).left ⊆ ((a ≫ π).left ⁻¹ᵁ i.1 : Set T.left) := by
        rintro z -
        change (a ≫ π).left z ∈ i.1
        rw [hab]
        exact (b.left z).2
      obtain ⟨l, hl⟩ := (chart_open i T _ _ (pullHom α a (a ≫ e) (a ≫ π)) T (𝟙 T)).2 hr
      have hla : l ≫ φ = a := by
        apply rep.homEquiv.injective
        rw [hφl, ← hl, ← hhom]
        simp
      have hlb : l ≫ snd G (V i) = b := by
        have := hj i
        apply (cancel_mono (j i)).1
        rw [Category.assoc, ← hw, reassoc_of% hla, hab]
      refine ⟨l, ⟨hla, hlb⟩, fun l' hl' => hinj i _ _ ?_⟩
      rw [← hφl, ← hφl, hl'.1, hla]
    refine ⟨φ, IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
      (fun s => (huni _ s.fst s.snd s.condition).choose)
      (fun s => (huni _ s.fst s.snd s.condition).choose_spec.1.1)
      (fun s => (huni _ s.fst s.snd s.condition).choose_spec.1.2)
      (fun s m h1 h2 => (huni _ s.fst s.snd s.condition).choose_spec.2 m ⟨h1, h2⟩))⟩
  have hcover : (⨆ i : I, i.1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hp⟩ := hloc x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hp⟩, hU⟩
  have hGsurj : Surjective G.hom := by
    have h : (η[G]).left ≫ G.hom = 𝟙 S0 := Over.w η[G]
    have : Surjective ((η[G]).left ≫ G.hom) := by rw [h]; exact ⟨fun x => ⟨x, rfl⟩⟩
    exact Surjective.of_comp (η[G]).left G.hom
  have hlocal : ∀ (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
      [Q.IsStableUnderBaseChange], Q G.hom → Q π.left := by
    intro Q _ _ hQ
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun i : I => i.1) hcover fun i => ?_
    obtain ⟨φ, h⟩ := hpb i
    have h' : IsPullback φ.left (snd G (V i)).left π.left i.1.ι := h.map (Over.forget S0)
    have hsnd : Q (snd G (V i)).left := by
      rw [Over.snd_left]
      exact MorphismProperty.pullback_snd _ _ hQ
    have h'' := isPullback_morphismRestrict π.left i.1
    have e : (h'.flip.isoIsPullback _ _ h'').hom ≫ (π.left ∣_ i.1) =
        (snd G (V i)).left := IsPullback.isoIsPullback_hom_fst _ _ h'.flip h''
    rw [← e] at hsnd
    exact (MorphismProperty.cancel_left_of_respectsIso Q _ _).1 hsnd
  have : IsZariskiLocalAtTarget @Flat := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  exact ⟨E, π, e, α, huniq, hlocal @Flat inferInstance, hlocal @Surjective hGsurj,
    hlocal @LocallyOfFinitePresentation inferInstance⟩

end HodgeAtoms.Stack
