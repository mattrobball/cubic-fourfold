module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

/-!
# Coequalizer property of an étale atlas with its kernel pair

Given an algebraic space `Q` with an étale atlas `q : U ⟶ Q` and kernel pair `t, s : R ⇉ U`
(`IsPullback (yoneda.map t) (yoneda.map s) q.hom q.hom`), every morphism `φ : U ⟶ A` into an
algebraic space `A` coequalizing `t` and `s` factors uniquely through `q`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An étale atlas `q : U ⟶ Q` with kernel pair `(t, s) : R ⇉ U` is a coequalizer of `t` and `s`
in the category of algebraic spaces. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_coequalizer"]
theorem etaleEquivRel_coequalizer {U R : Scheme.{u}} (s t : R ⟶ U)
    (Q : AlgSpace.{u}) (q : AlgSpace.ofScheme.obj U ⟶ Q)
    (hq : EtaleAtlas q.hom)
    (hpb : IsPullback (yoneda.map t) (yoneda.map s) q.hom q.hom)
    (A : AlgSpace.{u}) (φ : AlgSpace.ofScheme.obj U ⟶ A)
    (hφ : AlgSpace.ofScheme.map t ≫ φ = AlgSpace.ofScheme.map s ≫ φ) :
    ∃! f : Q ⟶ A, q ≫ f = φ := by
  have hA : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 A.property.isSheaf
  have hφ_eq : ∀ {W : Scheme.{u}} (v₁ v₂ : W ⟶ U),
      yoneda.map v₁ ≫ q.hom = yoneda.map v₂ ≫ q.hom →
      φ.hom.app (op W) v₁ = φ.hom.app (op W) v₂ := by
    intro W v₁ v₂ hqeq
    let r : W ⟶ R := yoneda.preimage (hpb.lift (yoneda.map v₁) (yoneda.map v₂) hqeq)
    have hrt : r ≫ t = v₁ := yoneda.map_injective (by
      rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_fst])
    have hrs : r ≫ s = v₂ := yoneda.map_injective (by
      rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd])
    have h1 : φ.hom.app (op W) v₁ = (AlgSpace.ofScheme.map t ≫ φ).hom.app (op W) r := by
      rw [← hrt]
      rfl
    have h2 : φ.hom.app (op W) v₂ = (AlgSpace.ofScheme.map s ≫ φ).hom.app (op W) r := by
      rw [← hrs]
      rfl
    rw [h1, h2, hφ]
  have hφ_nat : ∀ {W₁ W₂ : Scheme.{u}} (a : W₁ ⟶ W₂) (v : W₂ ⟶ U),
      A.obj.map a.op (φ.hom.app (op W₂) v) = φ.hom.app (op W₁) (a ≫ v) := by
    intro W₁ W₂ a v
    exact (ConcreteCategory.congr_hom (φ.hom.naturality a.op) v).symm
  let hr := hq.relativelyRepresentable
  -- For each `T` and `x ∈ Q(T)`, amalgamate `φ(v)` along the fppf cover `u : U ×_Q T ⟶ T`.
  have hex : ∀ (T : Scheme.{u}) (x : Q.obj.obj (op T)),
      ∃! y : A.obj.obj (op T),
        ∀ (W : Scheme.{u}) (h : W ⟶ T) (v : W ⟶ U),
          q.hom.app (op W) v = Q.obj.map h.op x →
          A.obj.map h.op y = φ.hom.app (op W) v := by
    intro T x
    let gx : yoneda.obj T ⟶ Q.obj := yonedaEquiv.symm x
    let u : hr.pullback gx ⟶ T := hr.snd gx
    let v : hr.pullback gx ⟶ U := hr.fst' gx
    have hEt_u : Etale u := hq.etale_snd gx
    have hSurj_u : Surjective u := hq.surjective_snd gx
    have hS : Sieve.generate (Presieve.singleton u) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage u)
    have huv : yoneda.map v ≫ q.hom = yoneda.map u ≫ gx := by
      simpa [v, u, Functor.relativelyRepresentable.map_fst'] using hr.w gx
    have hyq : ∀ {W : Scheme.{u}} (w : W ⟶ U),
        yonedaEquiv (yoneda.map w ≫ q.hom) = q.hom.app (op W) w := by
      intro W w
      change q.hom.app (op W) (𝟙 W ≫ w) = q.hom.app (op W) w
      rw [Category.id_comp]
    have huv_app : ∀ {W : Scheme.{u}} (l : W ⟶ hr.pullback gx),
        q.hom.app (op W) (l ≫ v) = Q.obj.map (l ≫ u).op x := by
      intro W l
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app huv (op W)) l
      change q.hom.app (op W) (l ≫ v) = Q.obj.map (l ≫ u).op x at h1
      exact h1
    let fam : Presieve.FamilyOfElements A.obj (Sieve.generate (Presieve.singleton u)).arrows :=
      fun W h hh =>
        let l : W ⟶ hr.pullback gx := Classical.choose (show ∃ l : W ⟶ hr.pullback gx, l ≫ u = h by
          rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
          exact ⟨l, rfl⟩)
        φ.hom.app (op W) (l ≫ v)
    have hfam_eq : ∀ {W : Scheme.{u}} {h : W ⟶ T} (hh : (Sieve.generate (Presieve.singleton u)).arrows h)
        (l : W ⟶ hr.pullback gx), l ≫ u = h → fam h hh = φ.hom.app (op W) (l ≫ v) := by
      intro W h hh l hl
      dsimp only [fam]
      set l₀ := Classical.choose (show ∃ l : W ⟶ hr.pullback gx, l ≫ u = h by
        rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
        exact ⟨l, rfl⟩)
      have hl₀ : l₀ ≫ u = h := Classical.choose_spec (show ∃ l : W ⟶ hr.pullback gx, l ≫ u = h by
        rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
        exact ⟨l, rfl⟩)
      apply hφ_eq
      apply yonedaEquiv.injective
      rw [hyq, hyq, huv_app, huv_app, hl₀, hl]
    have hcompat : fam.Compatible := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hg
      rcases hf₁ with ⟨_, l₁, _, ⟨⟩, rfl⟩
      rcases hf₂ with ⟨_, l₂, _, ⟨⟩, rfl⟩
      rw [hfam_eq ⟨_, l₁, u, Presieve.singleton_self u, rfl⟩ l₁ rfl,
        hfam_eq ⟨_, l₂, u, Presieve.singleton_self u, rfl⟩ l₂ rfl, hφ_nat, hφ_nat]
      apply hφ_eq
      apply yonedaEquiv.injective
      rw [hyq, hyq, ← Category.assoc, ← Category.assoc, huv_app, huv_app,
        Category.assoc, Category.assoc, hg]
    let y : A.obj.obj (op T) := (hA _ hS).amalgamate fam hcompat
    have hy_u : A.obj.map u.op y = φ.hom.app (op (hr.pullback gx)) v := by
      have hu_mem : (Sieve.generate (Presieve.singleton u)).arrows u :=
        ⟨hr.pullback gx, 𝟙 _, u, Presieve.singleton_self u, Category.id_comp u⟩
      have h1 := (hA _ hS).valid_glue hcompat u hu_mem
      rw [hfam_eq hu_mem (𝟙 _) (Category.id_comp u), Category.id_comp] at h1
      exact h1
    refine ⟨y, ?_, ?_⟩
    · intro W h w hw
      -- Pull back the fppf cover `u` along `h : W ⟶ T` to compare `A.map h.op y` and `φ(w)`.
      let p₁ : pullback u h ⟶ hr.pullback gx := pullback.fst u h
      let p₂ : pullback u h ⟶ W := pullback.snd u h
      have hEt_p₂ : Etale p₂ := inferInstance
      have hSurj_p₂ : Surjective p₂ := inferInstance
      have hSW : Sieve.generate (Presieve.singleton p₂) ∈ Scheme.fppfTopology W :=
        Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage p₂)
      apply (hA _ hSW).isSeparatedFor.ext
      rintro Z k ⟨_, l, _, ⟨⟩, rfl⟩
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      apply congrArg (A.obj.map l.op)
      rw [← Functor.map_comp_apply, ← op_comp, ← pullback.condition, op_comp,
        Functor.map_comp_apply, hy_u, hφ_nat, hφ_nat]
      apply hφ_eq
      apply yonedaEquiv.injective
      rw [hyq, hyq, huv_app]
      have hnat := ConcreteCategory.congr_hom (q.hom.naturality p₂.op) w
      change q.hom.app (op (pullback u h)) (p₂ ≫ w) = Q.obj.map p₂.op (q.hom.app (op W) w) at hnat
      rw [hnat, hw, ← Functor.map_comp_apply, ← op_comp, pullback.condition]
    · intro y' hy'
      apply (hA _ hS).isSeparatedFor.ext
      rintro Z k ⟨_, l, _, ⟨⟩, rfl⟩
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      apply congrArg (A.obj.map l.op)
      rw [hy_u]
      exact hy' (hr.pullback gx) u v (by simpa [Category.id_comp] using huv_app (𝟙 _))
  let fApp (T : Scheme.{u}ᵒᵖ) (x : Q.obj.obj T) : A.obj.obj T :=
    Classical.choose (hex T.unop x)
  have hfApp_spec : ∀ (T : Scheme.{u}) (x : Q.obj.obj (op T))
      (W : Scheme.{u}) (h : W ⟶ T) (v : W ⟶ U),
      q.hom.app (op W) v = Q.obj.map h.op x →
      A.obj.map h.op (fApp (op T) x) = φ.hom.app (op W) v :=
    fun T x => (Classical.choose_spec (hex T x)).1
  have hfApp_uniq : ∀ (T : Scheme.{u}) (x : Q.obj.obj (op T)) (y : A.obj.obj (op T)),
      (∀ (W : Scheme.{u}) (h : W ⟶ T) (v : W ⟶ U),
        q.hom.app (op W) v = Q.obj.map h.op x →
        A.obj.map h.op y = φ.hom.app (op W) v) →
      y = fApp (op T) x :=
    fun T x => (Classical.choose_spec (hex T x)).2
  let fHom : Q.obj ⟶ A.obj :=
    { app := fun T => TypeCat.ofHom (fApp T)
      naturality := by
        intro T₁ T₂ k
        ext x
        change fApp T₂ (Q.obj.map k x) = A.obj.map k (fApp T₁ x)
        symm
        apply hfApp_uniq T₂.unop (Q.obj.map k x) (A.obj.map k (fApp T₁ x))
        intro W h v hv
        have hk : k = k.unop.op := rfl
        rw [hk, ← Functor.map_comp_apply, ← op_comp]
        exact hfApp_spec T₁.unop x W (h ≫ k.unop) v (by
          simpa [op_comp, Functor.map_comp_apply] using hv) }
  let f : Q ⟶ A := ObjectProperty.homMk fHom
  refine ⟨f, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    ext T v
    have h1 := hfApp_spec T.unop (q.hom.app T v) T.unop (𝟙 T.unop) v (by simp)
    simpa [f, fHom] using h1
  · intro f' hf'
    apply ObjectProperty.hom_ext
    ext T x
    apply hfApp_uniq T.unop x (f'.hom.app T x)
    intro W h v hv
    have hnat : A.obj.map h.op (f'.hom.app T x) = f'.hom.app (op W) (Q.obj.map h.op x) :=
      (ConcreteCategory.congr_hom (f'.hom.naturality h.op) x).symm
    rw [hnat, ← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun m => m.hom) hf') (op W)) v

end HodgeAtoms.Stack
