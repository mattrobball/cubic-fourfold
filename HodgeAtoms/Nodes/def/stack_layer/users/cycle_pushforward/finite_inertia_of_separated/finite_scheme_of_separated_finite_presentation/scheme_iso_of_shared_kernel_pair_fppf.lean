module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Quotient isomorphism for an algebraic space and a scheme with shared kernel pair

If `G` is an fppf sheaf on schemes with an étale atlas `a : h_U ⟶ G`, and `q : U ⟶ M` is a flat,
surjective morphism of schemes locally of finite presentation having the same kernel pair
`t, s : R ⇉ U` as `a`, then `h_M ≅ G` compatibly with `q` and `a`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- If `G` is an fppf sheaf on schemes, `a : h_U ⟶ G` is an étale atlas, `q : U ⟶ M` is flat,
surjective, and locally of finite presentation, and `t, s : R ⟶ U` is the kernel pair of both
`a` (in presheaves) and `q` (in schemes), then there is an isomorphism `e : h_M ≅ G` with
`h_q ≫ e.hom = a` (Stacks Project, Lemma 39.20.3, Tag 023Q). -/
@[blueprint "finite_inertia_of_separated.scheme_iso_of_shared_kernel_pair_fppf"]
theorem scheme_iso_of_shared_kernel_pair_fppf
    {G : SchemePresheaf.{u}} (hG : Presheaf.IsSheaf Scheme.fppfTopology G)
    {U M R : Scheme.{u}} {a : yoneda.obj U ⟶ G} (ha : EtaleAtlas a)
    {q : U ⟶ M} [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    {t s : R ⟶ U}
    (hpb : IsPullback (yoneda.map t) (yoneda.map s) a a)
    (hkp : IsKernelPair q t s) :
    ∃ e : yoneda.obj M ≅ G, yoneda.map q ≫ e.hom = a := by
  have hM_sheaf : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj M) :=
    (IsAlgebraicSpace.yoneda_obj M).isSheaf
  have fppf_singleton : ∀ {F : SchemePresheaf.{u}} (_ : Presheaf.IsSheaf Scheme.fppfTopology F)
      {W T : Scheme.{u}} (w : W ⟶ T) [Flat w] [Surjective w] [LocallyOfFinitePresentation w],
      Presieve.IsSheafFor F (Presieve.singleton w) := by
    intro F hF W T w _ _ _
    rw [Presieve.isSheafFor_iff_generate]
    exact hF.isSheafFor _ (Precoverage.generate_mem_toGrothendieck w.singleton_mem_fppfPrecoverage)
  have hrel_iff : ∀ {Z : Scheme.{u}} (u₁ u₂ : Z ⟶ U),
      u₁ ≫ q = u₂ ≫ q ↔ yoneda.map u₁ ≫ a = yoneda.map u₂ ≫ a := by
    intro Z u₁ u₂
    constructor
    · intro h
      let r : Z ⟶ R := hkp.lift u₁ u₂ h
      have hr₁ : r ≫ t = u₁ := hkp.lift_fst u₁ u₂ h
      have hr₂ : r ≫ s = u₂ := hkp.lift_snd u₁ u₂ h
      calc
        yoneda.map u₁ ≫ a = yoneda.map (r ≫ t) ≫ a := by rw [hr₁]
        _ = yoneda.map r ≫ (yoneda.map t ≫ a) := by rw [Functor.map_comp, Category.assoc]
        _ = yoneda.map r ≫ (yoneda.map s ≫ a) := by rw [hpb.w]
        _ = yoneda.map (r ≫ s) ≫ a := by rw [Functor.map_comp, Category.assoc]
        _ = yoneda.map u₂ ≫ a := by rw [hr₂]
    · intro h
      let r' : yoneda.obj Z ⟶ yoneda.obj R := hpb.lift (yoneda.map u₁) (yoneda.map u₂) h
      let r : Z ⟶ R := yoneda.preimage r'
      have hr₁ : r ≫ t = u₁ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage]; exact hpb.lift_fst _ _ h)
      have hr₂ : r ≫ s = u₂ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage]; exact hpb.lift_snd _ _ h)
      calc
        u₁ ≫ q = (r ≫ t) ≫ q := by rw [hr₁]
        _ = r ≫ (t ≫ q) := Category.assoc _ _ _
        _ = r ≫ (s ≫ q) := by rw [hkp.w]
        _ = (r ≫ s) ≫ q := (Category.assoc _ _ _).symm
        _ = u₂ ≫ q := by rw [hr₂]
  have hex_hom : ∀ (T : Scheme.{u}) (y : T ⟶ M),
      ∃! x : G.obj (op T),
        G.map (pullback.snd q y).op x = a.app (op (pullback q y)) (pullback.fst q y) := by
    intro T y
    let w₁ : pullback q y ⟶ U := pullback.fst q y
    let w₂ : pullback q y ⟶ T := pullback.snd q y
    have hsh := (Presieve.isSheafFor_singleton).1 (fppf_singleton hG w₂)
    refine hsh (a.app (op (pullback q y)) w₁) fun {Z} p₁ p₂ hp => ?_
    have hqeq : (p₁ ≫ w₁) ≫ q = (p₂ ≫ w₁) ≫ q := by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, hp]
    have haeq : yoneda.map (p₁ ≫ w₁) ≫ a = yoneda.map (p₂ ≫ w₁) ≫ a := (hrel_iff _ _).1 hqeq
    have h1 := congrArg (fun f => f (𝟙 Z)) (NatTrans.congr_app haeq (op Z))
    have hn1 : a.app (op Z) (p₁ ≫ w₁) = G.map p₁.op (a.app (op (pullback q y)) w₁) := by
      simpa using congrArg (fun f => f w₁) (a.naturality p₁.op)
    have hn2 : a.app (op Z) (p₂ ≫ w₁) = G.map p₂.op (a.app (op (pullback q y)) w₁) := by
      simpa using congrArg (fun f => f w₁) (a.naturality p₂.op)
    rw [← hn1, ← hn2]
    simpa using h1
  let hr := ha.relativelyRepresentable
  have hex_inv : ∀ (T : Scheme.{u}) (x : G.obj (op T)),
      let x' : yoneda.obj T ⟶ G := yonedaEquiv.symm x
      let w₁ : hr.pullback x' ⟶ U := yoneda.preimage (hr.fst x')
      let w₂ : hr.pullback x' ⟶ T := hr.snd x'
      ∃! y : T ⟶ M, w₂ ≫ y = w₁ ≫ q := by
    intro T x
    dsimp only
    let x' : yoneda.obj T ⟶ G := yonedaEquiv.symm x
    let w₁ : hr.pullback x' ⟶ U := yoneda.preimage (hr.fst x')
    let w₂ : hr.pullback x' ⟶ T := hr.snd x'
    have : Etale w₂ := ha.etale_snd x'
    have : Surjective w₂ := ha.surjective_snd x'
    have hsh := (Presieve.isSheafFor_singleton).1 (fppf_singleton hM_sheaf w₂)
    refine hsh (w₁ ≫ q) fun {Z} p₁ p₂ hp => ?_
    change p₁ ≫ (w₁ ≫ q) = p₂ ≫ (w₁ ≫ q)
    rw [← Category.assoc, ← Category.assoc]
    apply (hrel_iff _ _).2
    have hw : yoneda.map w₁ ≫ a = yoneda.map w₂ ≫ x' := by
      rw [yoneda.map_preimage]
      exact hr.w x'
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hw,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hp]
  let homApp : ∀ (T : Scheme.{u}), (T ⟶ M) → G.obj (op T) :=
    fun T y => Classical.choose (hex_hom T y)
  have homApp_spec : ∀ (T : Scheme.{u}) (y : T ⟶ M),
      G.map (pullback.snd q y).op (homApp T y) = a.app (op (pullback q y)) (pullback.fst q y) :=
    fun T y => (Classical.choose_spec (hex_hom T y)).1
  have homApp_uniq : ∀ (T : Scheme.{u}) (y : T ⟶ M) (x : G.obj (op T)),
      G.map (pullback.snd q y).op x = a.app (op (pullback q y)) (pullback.fst q y) →
        x = homApp T y :=
    fun T y x hx => (Classical.choose_spec (hex_hom T y)).2 x hx
  have homApp_pull : ∀ {W T : Scheme.{u}} (y : T ⟶ M) (w : W ⟶ T) (u : W ⟶ U),
      u ≫ q = w ≫ y → G.map w.op (homApp T y) = a.app (op W) u := by
    intro W T y w u hwu
    let k : W ⟶ pullback q y := pullback.lift u w hwu
    have hk1 : k ≫ pullback.fst q y = u := pullback.lift_fst u w hwu
    have hk2 : k ≫ pullback.snd q y = w := pullback.lift_snd u w hwu
    calc
      G.map w.op (homApp T y) = G.map (k ≫ pullback.snd q y).op (homApp T y) := by rw [hk2]
      _ = G.map k.op (G.map (pullback.snd q y).op (homApp T y)) := by simp
      _ = G.map k.op (a.app (op (pullback q y)) (pullback.fst q y)) := by rw [homApp_spec]
      _ = a.app (op W) (k ≫ pullback.fst q y) := by
        simpa using (congrArg (fun f => f (pullback.fst q y)) (a.naturality k.op)).symm
      _ = a.app (op W) u := by rw [hk1]
  let eHom : yoneda.obj M ⟶ G :=
    { app := fun T => TypeCat.ofHom (homApp (unop T))
      naturality := fun {T₁ T₂} f => by
        ext y
        change homApp (unop T₂) (f.unop ≫ y) = G.map f (homApp (unop T₁) y)
        symm
        apply homApp_uniq
        have hcomp : G.map (pullback.snd q (f.unop ≫ y)).op (G.map f (homApp (unop T₁) y)) =
            G.map (pullback.snd q (f.unop ≫ y) ≫ f.unop).op (homApp (unop T₁) y) := by
          simp
        rw [hcomp]
        exact homApp_pull y (pullback.snd q (f.unop ≫ y) ≫ f.unop)
          (pullback.fst q (f.unop ≫ y)) (by rw [pullback.condition, Category.assoc]) }
  have hqe : yoneda.map q ≫ eHom = a := by
    ext T u
    change homApp (unop T) (u ≫ q) = a.app T u
    symm
    apply homApp_uniq
    have hu : (pullback.fst q (u ≫ q)) ≫ q = (pullback.snd q (u ≫ q) ≫ u) ≫ q := by
      rw [Category.assoc, pullback.condition]
    have haeq : yoneda.map (pullback.fst q (u ≫ q)) ≫ a =
        yoneda.map (pullback.snd q (u ≫ q) ≫ u) ≫ a := (hrel_iff _ _).1 hu
    have h1 := congrArg (fun f => f (𝟙 (pullback q (u ≫ q))))
      (NatTrans.congr_app haeq (op (pullback q (u ≫ q))))
    have hn : a.app (op (pullback q (u ≫ q))) (pullback.snd q (u ≫ q) ≫ u) =
        G.map (pullback.snd q (u ≫ q)).op (a.app T u) := by
      simpa using congrArg (fun f => f u) (a.naturality (pullback.snd q (u ≫ q)).op)
    rw [← hn]
    simpa using h1.symm
  let invApp : ∀ (T : Scheme.{u}), G.obj (op T) → (T ⟶ M) :=
    fun T x => Classical.choose (hex_inv T x)
  have invApp_spec : ∀ (T : Scheme.{u}) (x : G.obj (op T)),
      hr.snd (yonedaEquiv.symm x) ≫ invApp T x =
        yoneda.preimage (hr.fst (yonedaEquiv.symm x)) ≫ q :=
    fun T x => (Classical.choose_spec (hex_inv T x)).1
  have invApp_uniq : ∀ (T : Scheme.{u}) (x : G.obj (op T)) (y : T ⟶ M),
      hr.snd (yonedaEquiv.symm x) ≫ y =
        yoneda.preimage (hr.fst (yonedaEquiv.symm x)) ≫ q → y = invApp T x :=
    fun T x y hy => (Classical.choose_spec (hex_inv T x)).2 y hy
  have invApp_pull : ∀ {W T : Scheme.{u}} (x : G.obj (op T)) (w : W ⟶ T) (u : W ⟶ U),
      yoneda.map u ≫ a = yoneda.map w ≫ yonedaEquiv.symm x →
        w ≫ invApp T x = u ≫ q := by
    intro W T x w u hwu
    let x' := yonedaEquiv.symm x
    let k : W ⟶ hr.pullback x' := hr.lift (yoneda.map u) w hwu
    have hk1 : k ≫ yoneda.preimage (hr.fst x') = u := yoneda.map_injective (by
      rw [Functor.map_comp, yoneda.map_preimage]; exact hr.lift_fst _ _ hwu)
    have hk2 : k ≫ hr.snd x' = w := hr.lift_snd _ _ hwu
    calc
      w ≫ invApp T x = (k ≫ hr.snd x') ≫ invApp T x := by rw [hk2]
      _ = k ≫ (hr.snd x' ≫ invApp T x) := Category.assoc _ _ _
      _ = k ≫ (yoneda.preimage (hr.fst x') ≫ q) := by rw [invApp_spec]
      _ = (k ≫ yoneda.preimage (hr.fst x')) ≫ q := (Category.assoc _ _ _).symm
      _ = u ≫ q := by rw [hk1]
  let eInv : G ⟶ yoneda.obj M :=
    { app := fun T => TypeCat.ofHom (invApp (unop T))
      naturality := fun {T₁ T₂} f => by
        ext x
        change invApp (unop T₂) (G.map f x) = f.unop ≫ invApp (unop T₁) x
        symm
        apply invApp_uniq
        rw [← Category.assoc]
        apply invApp_pull
        rw [yoneda.map_preimage, Functor.map_comp, Category.assoc]
        have hfx : yoneda.map f.unop ≫ yonedaEquiv.symm x = yonedaEquiv.symm (G.map f x) := by
          apply yonedaEquiv.injective
          simp [yonedaEquiv]
        rw [hfx]
        exact hr.w (yonedaEquiv.symm (G.map f x)) }
  have hhom_inv : eHom ≫ eInv = 𝟙 (yoneda.obj M) := by
    ext T y
    change invApp (unop T) (homApp (unop T) y) = y
    symm
    apply invApp_uniq
    let x := homApp (unop T) y
    let x' := yonedaEquiv.symm x
    let w₁ := yoneda.preimage (hr.fst x')
    let w₂ := hr.snd x'
    let P := pullback q (w₂ ≫ y)
    let p₁ : P ⟶ U := pullback.fst q (w₂ ≫ y)
    let p₂ : P ⟶ hr.pullback x' := pullback.snd q (w₂ ≫ y)
    have hsh := (Presieve.isSheafFor_singleton).1 (fppf_singleton hM_sheaf p₂)
    have hagree : p₂ ≫ (w₂ ≫ y) = p₂ ≫ (w₁ ≫ q) := by
      rw [← pullback.condition, ← Category.assoc]
      apply (hrel_iff _ _).2
      have h1 : yoneda.map p₁ ≫ a = yoneda.map (p₂ ≫ w₂) ≫ x' := by
        apply yonedaEquiv.injective
        have hpull := homApp_pull y (p₂ ≫ w₂) p₁ (by rw [pullback.condition, Category.assoc])
        change a.app (op P) (𝟙 P ≫ p₁) = x'.app (op P) (𝟙 P ≫ (p₂ ≫ w₂))
        rw [Category.id_comp, Category.id_comp]
        have hx' : x'.app (op P) (p₂ ≫ w₂) = G.map (p₂ ≫ w₂).op x := by
          simp [x', yonedaEquiv]
        rw [hx', hpull]
      have h2 : yoneda.map (p₂ ≫ w₁) ≫ a = yoneda.map (p₂ ≫ w₂) ≫ x' := by
        dsimp only [w₁, w₂]
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          yoneda.map_preimage, hr.w]
      exact h1.trans h2.symm
    exact (hsh (p₂ ≫ (w₂ ≫ y)) fun {Z} g₁ g₂ hg => by
      change g₁ ≫ (p₂ ≫ (w₂ ≫ y)) = g₂ ≫ (p₂ ≫ (w₂ ≫ y))
      rw [← Category.assoc, ← Category.assoc, hg, Category.assoc, Category.assoc]).unique
      rfl hagree.symm
  have hinv_hom : eInv ≫ eHom = 𝟙 G := by
    ext T x
    change homApp (unop T) (invApp (unop T) x) = x
    let x' := yonedaEquiv.symm x
    let w₁ := yoneda.preimage (hr.fst x')
    let w₂ := hr.snd x'
    have : Etale w₂ := ha.etale_snd x'
    have : Surjective w₂ := ha.surjective_snd x'
    have hsh := (Presieve.isSheafFor_singleton).1 (fppf_singleton hG w₂)
    have h1 : G.map w₂.op (homApp (unop T) (invApp (unop T) x)) = a.app (op (hr.pullback x')) w₁ :=
      homApp_pull (invApp (unop T) x) w₂ w₁ (invApp_spec (unop T) x).symm
    have h2 : G.map w₂.op x = a.app (op (hr.pullback x')) w₁ := by
      have hw : yoneda.map w₁ ≫ a = yoneda.map w₂ ≫ x' := by
        rw [yoneda.map_preimage]; exact hr.w x'
      have h := congrArg (fun f => f (𝟙 (hr.pullback x')))
        (NatTrans.congr_app hw (op (hr.pullback x')))
      have hx' : x'.app (op (hr.pullback x')) w₂ = G.map w₂.op x := by
        simp [x', yonedaEquiv]
      simpa [hx'] using h.symm
    exact (hsh (a.app (op (hr.pullback x')) w₁) fun {Z} g₁ g₂ hg => by
      have hcomp : ∀ g : Z ⟶ hr.pullback x',
          G.map g.op (G.map w₂.op x) = G.map (g ≫ w₂).op x := fun g => by
        rw [op_comp, G.map_comp]; rfl
      rw [← h2, hcomp g₁, hcomp g₂, hg]).unique h1 h2
  exact ⟨{ hom := eHom, inv := eInv, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }, hqe⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
