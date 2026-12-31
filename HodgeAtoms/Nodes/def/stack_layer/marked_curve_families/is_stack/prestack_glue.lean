module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

section GlueAlongCover

open Limits

variable {B : Scheme.{u}} {P Q : Scheme.{u}ᵒᵖ ⥤ Type u}
  (p : P ⟶ yoneda.obj B) (q : Q ⟶ yoneda.obj B)

/-- Two maps from a representable presheaf into an fppf sheaf agree if they agree on an fppf
covering sieve. -/
private lemma yoneda_hom_ext_of_cover (hQ : Presieve.IsSheaf Scheme.fppfTopology Q)
    {U : Scheme.{u}} (S : Sieve U) (hS : S ∈ Scheme.fppfTopology U) {α β : yoneda.obj U ⟶ Q}
    (h : ∀ ⦃W : Scheme.{u}⦄ (g : W ⟶ U), S g → yoneda.map g ≫ α = yoneda.map g ≫ β) :
    α = β := by
  apply yonedaEquiv.injective
  refine (hQ.isSeparated S hS).ext fun W g hg => ?_
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, h g hg]

private lemma yonedaEquiv_symm_comp_eq (s : P.obj (op (U : Scheme.{u}))) :
    yonedaEquiv.symm s ≫ p = yoneda.map (p.app (op U) s) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]

/-- **Gluing a morphism of presheaves over `B` along an fppf cover of `B`.** Given, for every
arrow `f : Y ⟶ B` of an fppf-covering sieve, a morphism `Φ f` over `Y` between the base changes
of `P` and `Q` along `f`, compatible with further base change, and `Q` an fppf sheaf, there is a
morphism `ψ : P ⟶ Q` over `B` whose base change along each `f` is `Φ f`. -/
private lemma glue_along_cover (hQ : Presieve.IsSheaf Scheme.fppfTopology Q)
    (R₀ : Sieve B) (hR₀ : R₀ ∈ Scheme.fppfTopology B)
    (Φ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B), R₀ f →
      (pullback p (yoneda.map f) ⟶ pullback q (yoneda.map f)))
    (hΦ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B) (hf : R₀ f),
      Φ f hf ≫ pullback.snd _ _ = pullback.snd _ _)
    (hcomp : ∀ ⦃Y Y' : Scheme.{u}⦄ (h : Y' ⟶ Y) (f : Y ⟶ B) (hf : R₀ f) (hf' : R₀ (h ≫ f)),
      Φ (h ≫ f) hf' ≫ pullback.fst q _ =
        pullback.lift (pullback.fst p (yoneda.map (h ≫ f)))
          (pullback.snd p (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) ≫
          Φ f hf ≫ pullback.fst q _) :
    ∃ ψ : P ⟶ Q, ψ ≫ q = p ∧ ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B) (hf : R₀ f),
      Φ f hf ≫ pullback.fst q _ = pullback.fst p _ ≫ ψ := by
  -- the value at a point `a` of `P` lying over `h ≫ f`
  have hv : ∀ ⦃W Y : Scheme.{u}⦄ (a : yoneda.obj W ⟶ P) (h : W ⟶ Y) (f : Y ⟶ B) (hf : R₀ f)
      (hf' : R₀ (h ≫ f)) (ha : a ≫ p = yoneda.map (h ≫ f)),
      pullback.lift a (𝟙 _) (by rw [ha, Category.id_comp]) ≫ Φ (h ≫ f) hf' ≫
          pullback.fst q _ =
        pullback.lift a (yoneda.map h) (by rw [ha, Functor.map_comp]) ≫ Φ f hf ≫
          pullback.fst q _ := by
    intro W Y a h f hf hf' ha
    have e : pullback.lift a (𝟙 _) (by rw [ha, Category.id_comp]) ≫
        pullback.lift (pullback.fst p (yoneda.map (h ≫ f)))
          (pullback.snd p (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) =
        pullback.lift a (yoneda.map h) (by rw [ha, Functor.map_comp]) := by
      apply pullback.hom_ext <;> simp
    rw [hcomp h f hf hf', ← Category.assoc, e]
  have hcongr : ∀ ⦃W : Scheme.{u}⦄ (a₁ a₂ : yoneda.obj W ⟶ P) (f₁ f₂ : W ⟶ B)
      (h₁ : a₁ ≫ p = 𝟙 _ ≫ yoneda.map f₁) (h₂ : a₂ ≫ p = 𝟙 _ ≫ yoneda.map f₂)
      (hf₁ : R₀ f₁) (hf₂ : R₀ f₂), a₁ = a₂ → f₁ = f₂ →
      pullback.lift a₁ (𝟙 _) h₁ ≫ Φ f₁ hf₁ ≫ pullback.fst q _ =
        pullback.lift a₂ (𝟙 _) h₂ ≫ Φ f₂ hf₂ ≫ pullback.fst q _ := by
    rintro W a₁ a₂ f₁ f₂ h₁ h₂ hf₁ hf₂ rfl rfl
    rfl
  let π : ∀ ⦃U : Scheme.{u}⦄, P.obj (op U) → (U ⟶ B) := fun U s => p.app (op U) s
  have hS : ∀ ⦃U : Scheme.{u}⦄ (s : P.obj (op U)),
      R₀.pullback (π s) ∈ Scheme.fppfTopology U :=
    fun U s => Scheme.fppfTopology.pullback_stable _ hR₀
  let x : ∀ ⦃U : Scheme.{u}⦄ (s : P.obj (op U)),
      Presieve.FamilyOfElements Q (R₀.pullback (π s)).arrows :=
    fun U s W g hg => yonedaEquiv (pullback.lift (yoneda.map g ≫ yonedaEquiv.symm s) (𝟙 _)
      (by rw [Category.assoc, yonedaEquiv_symm_comp_eq, ← Functor.map_comp,
        Category.id_comp]) ≫ Φ (g ≫ π s) hg ≫ pullback.fst q _)
  have hx : ∀ ⦃U : Scheme.{u}⦄ (s : P.obj (op U)), (x s).Compatible := by
    intro U s
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' g k hg
    simp only [x]
    rw [yonedaEquiv_naturality]
    congr 1
    have hf2 : R₀ (k ≫ g ≫ π s) := R₀.downward_closed hg k
    have ha2 : (yoneda.map k ≫ yoneda.map g ≫ yonedaEquiv.symm s) ≫ p =
        yoneda.map (k ≫ g ≫ π s) := by
      rw [Category.assoc, Category.assoc, yonedaEquiv_symm_comp_eq, ← Functor.map_comp,
        ← Functor.map_comp]
    refine (hcongr _ (yoneda.map k ≫ yoneda.map g ≫ yonedaEquiv.symm s) _ (k ≫ g ≫ π s) _
      (by rw [ha2, Category.id_comp]) _ hf2 (by rw [Functor.map_comp, Category.assoc])
      (Category.assoc _ _ _)).trans ?_
    rw [hv (yoneda.map k ≫ yoneda.map g ≫ yonedaEquiv.symm s) k (g ≫ π s) hg hf2 ha2]
    have e2 : pullback.lift (yoneda.map k ≫ yoneda.map g ≫ yonedaEquiv.symm s) (yoneda.map k)
        (by rw [ha2, Functor.map_comp]) =
        yoneda.map k ≫ pullback.lift (yoneda.map g ≫ yonedaEquiv.symm s) (𝟙 _)
          (by rw [Category.assoc, yonedaEquiv_symm_comp_eq, ← Functor.map_comp,
            Category.id_comp]) := by
      apply pullback.hom_ext <;> simp
    rw [e2, Category.assoc]
  let ψapp : ∀ ⦃U : Scheme.{u}⦄, P.obj (op U) → Q.obj (op U) :=
    fun U s => (hQ _ (hS s)).amalgamate (x s) (hx s)
  have hψ : ∀ ⦃U W : Scheme.{u}⦄ (s : P.obj (op U)) (g : W ⟶ U) (hg : R₀ (g ≫ π s)),
      Q.map g.op (ψapp s) = x s g hg :=
    fun U W s g hg => (hQ _ (hS s)).valid_glue (hx s) g hg
  have hπnat : ∀ ⦃U U' : Scheme.{u}⦄ (k : U' ⟶ U) (s : P.obj (op U)),
      π (P.map k.op s) = k ≫ π s := fun U U' k s => by
    simp only [π]
    rw [NatTrans.naturality_apply]
    rfl
  let ψ : P ⟶ Q :=
    { app := fun U => TypeCat.ofHom (fun s => ψapp (U := U.unop) s)
      naturality := by
        intro U U' k
        ext s
        change ψapp (P.map k s) = Q.map k (ψapp s)
        refine ((hQ.isSeparated _ (hS (P.map k s))).ext fun W g hg => ?_)
        rw [hψ _ g hg, ← CategoryTheory.comp_apply, ← Functor.map_comp,
          show k ≫ g.op = (g ≫ k.unop).op from rfl]
        have hk := hπnat k.unop s
        have hg' : R₀ ((g ≫ k.unop) ≫ π s) := by
          rw [Category.assoc, ← hk]; exact hg
        rw [hψ s (g ≫ k.unop) hg']
        simp only [x]
        congr 1
        refine hcongr _ _ _ _ _ _ _ _ ?_ ?_
        · rw [yonedaEquiv_symm_map, ← Category.assoc, ← Functor.map_comp]
        · exact (congrArg (g ≫ ·) hk).trans (Category.assoc _ _ _).symm }
  refine ⟨ψ, ?_, ?_⟩
  · have hY : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj B) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    ext U s
    change q.app U (ψapp (U := U.unop) s) = p.app U s
    refine (hY.isSeparated _ (hS s)).ext fun W g hg => ?_
    rw [← NatTrans.naturality_apply q, hψ s g hg]
    simp only [x]
    rw [← yonedaEquiv_comp]
    simp only [Category.assoc, pullback.condition, reassoc_of% (hΦ (g ≫ π s) hg),
      pullback.lift_snd_assoc, Category.id_comp, yonedaEquiv_yoneda_map]
    rfl
  · intro Y f hf
    apply hom_ext_yoneda
    intro W z
    let a := z ≫ pullback.fst p (yoneda.map f)
    let c : W ⟶ Y := yonedaEquiv (z ≫ pullback.snd p (yoneda.map f))
    have hc : z ≫ pullback.snd p (yoneda.map f) = yoneda.map c := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map]
    have hap : a ≫ p = yoneda.map (c ≫ f) := by
      simp only [a, Category.assoc, pullback.condition, reassoc_of% hc, Functor.map_comp]
    have hcf : R₀ (c ≫ f) := R₀.downward_closed hf c
    let s : P.obj (op W) := yonedaEquiv a
    have hsa : yonedaEquiv.symm s = a := Equiv.symm_apply_apply _ _
    have hπs : π s = c ≫ f := by
      change p.app (op W) (yonedaEquiv a) = c ≫ f
      rw [← yonedaEquiv_comp, hap, yonedaEquiv_yoneda_map]
    have h1 : R₀ (𝟙 W ≫ π s) := by rw [Category.id_comp, hπs]; exact hcf
    apply yonedaEquiv.injective
    rw [show z ≫ pullback.fst p (yoneda.map f) ≫ ψ = a ≫ ψ from (Category.assoc _ _ _).symm,
      yonedaEquiv_comp a ψ]
    change _ = ψapp s
    have h2 : ψapp s = Q.map (𝟙 W).op (ψapp s) := by
      simp
    rw [h2, hψ s (𝟙 W) h1]
    simp only [x]
    congr 1
    refine Eq.symm ((hcongr _ a _ (c ≫ f) _ (by rw [hap, Category.id_comp]) _ hcf
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp, hsa]) (by rw [Category.id_comp, hπs])).trans ?_)
    rw [hv a c f hf hcf hap, ← Category.assoc, ← Category.assoc z]
    refine congrArg (fun t => t ≫ pullback.fst q (yoneda.map f)) ?_
    refine congrArg (fun t => t ≫ Φ f hf) ?_
    have e3 : pullback.lift a (yoneda.map c) (by rw [hap, Functor.map_comp]) = z := by
      apply pullback.hom_ext
      · simp [a]
      · simp [hc]
    exact e3

omit q in
/-- Uniqueness in `glue_along_cover`: morphisms into an fppf sheaf agreeing after base change
along every arrow of an fppf-covering sieve of `B` are equal. -/
private lemma hom_ext_along_cover (hQ : Presieve.IsSheaf Scheme.fppfTopology Q)
    (R₀ : Sieve B) (hR₀ : R₀ ∈ Scheme.fppfTopology B) {ψ₁ ψ₂ : P ⟶ Q}
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B), R₀ f →
      pullback.fst p (yoneda.map f) ≫ ψ₁ = pullback.fst p (yoneda.map f) ≫ ψ₂) :
    ψ₁ = ψ₂ := by
  apply hom_ext_yoneda
  intro U a
  let π : U ⟶ B := yonedaEquiv (a ≫ p)
  have ha : a ≫ p = yoneda.map π := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  refine yoneda_hom_ext_of_cover hQ (R₀.pullback π)
    (Scheme.fppfTopology.pullback_stable _ hR₀) fun W g hg => ?_
  have e : yoneda.map g ≫ a = pullback.lift (yoneda.map g ≫ a) (𝟙 _)
      (by rw [Category.assoc, ha, ← Functor.map_comp, Category.id_comp]) ≫
        pullback.fst p (yoneda.map (g ≫ π)) := (pullback.lift_fst _ _ _).symm
  have e1 := congrArg (· ≫ ψ₁) e
  have e2 := congrArg (· ≫ ψ₂) e
  simp only [Category.assoc] at e1 e2
  rw [e1, e2, h _ hg]

/-- `glue_along_cover` for isomorphisms: if every `Φ f` is an isomorphism and `P` is also an
fppf sheaf, the glued morphism is an isomorphism. -/
private lemma glue_along_cover_iso (hP : Presieve.IsSheaf Scheme.fppfTopology P)
    (hQ : Presieve.IsSheaf Scheme.fppfTopology Q)
    (R₀ : Sieve B) (hR₀ : R₀ ∈ Scheme.fppfTopology B)
    (Φ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B), R₀ f →
      (pullback p (yoneda.map f) ⟶ pullback q (yoneda.map f)))
    [hiso : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B) (hf : R₀ f), IsIso (Φ f hf)]
    (hΦ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B) (hf : R₀ f),
      Φ f hf ≫ pullback.snd _ _ = pullback.snd _ _)
    (hcomp : ∀ ⦃Y Y' : Scheme.{u}⦄ (h : Y' ⟶ Y) (f : Y ⟶ B) (hf : R₀ f) (hf' : R₀ (h ≫ f)),
      Φ (h ≫ f) hf' ≫ pullback.fst q _ =
        pullback.lift (pullback.fst p (yoneda.map (h ≫ f)))
          (pullback.snd p (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) ≫
          Φ f hf ≫ pullback.fst q _) :
    ∃ ψ : P ≅ Q, ψ.hom ≫ q = p ∧ ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ B) (hf : R₀ f),
      Φ f hf ≫ pullback.fst q _ = pullback.fst p _ ≫ ψ.hom := by
  obtain ⟨ψ, hψq, hψ⟩ := glue_along_cover p q hQ R₀ hR₀ Φ hΦ hcomp
  -- the base-change square for `Φ`
  have hsq : ∀ ⦃Y Y' : Scheme.{u}⦄ (h : Y' ⟶ Y) (f : Y ⟶ B) (hf : R₀ f) (hf' : R₀ (h ≫ f)),
      Φ (h ≫ f) hf' ≫ pullback.lift (pullback.fst q (yoneda.map (h ≫ f)))
          (pullback.snd q (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) =
        pullback.lift (pullback.fst p (yoneda.map (h ≫ f)))
          (pullback.snd p (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) ≫ Φ f hf := by
    intro Y Y' h f hf hf'
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hcomp h f hf hf']
      simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% (hΦ (h ≫ f) hf'), Category.assoc,
        hΦ f hf, pullback.lift_snd]
  obtain ⟨χ, hχp, hχ⟩ := glue_along_cover q p hP R₀ hR₀ (fun Y f hf => inv (Φ f hf))
    (fun Y f hf => by rw [IsIso.inv_comp_eq, hΦ f hf])
    (fun Y Y' h f hf hf' => by
      have e : inv (Φ (h ≫ f) hf') ≫ pullback.lift (pullback.fst p (yoneda.map (h ≫ f)))
          (pullback.snd p (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by rw [pullback.condition, Functor.map_comp, Category.assoc]) =
          pullback.lift (pullback.fst q (yoneda.map (h ≫ f)))
            (pullback.snd q (yoneda.map (h ≫ f)) ≫ yoneda.map h)
            (by rw [pullback.condition, Functor.map_comp, Category.assoc]) ≫ inv (Φ f hf) := by
        apply (cancel_epi (Φ (h ≫ f) hf')).1
        rw [IsIso.hom_inv_id_assoc, reassoc_of% (hsq h f hf hf'), IsIso.hom_inv_id,
          Category.comp_id]
      have e2 := congrArg (· ≫ pullback.fst p (yoneda.map f)) e
      simpa only [Category.assoc, pullback.lift_fst] using e2)
  refine ⟨⟨ψ, χ, ?_, ?_⟩, hψq, hψ⟩
  · refine hom_ext_along_cover p hP R₀ hR₀ fun Y f hf => ?_
    rw [← Category.assoc, ← hψ f hf, Category.assoc, ← hχ f hf, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · refine hom_ext_along_cover q hQ R₀ hR₀ fun Y f hf => ?_
    rw [← Category.assoc, ← hχ f hf, Category.assoc, ← hψ f hf, IsIso.inv_hom_id_assoc,
      Category.comp_id]

end GlueAlongCover

section MarkedCurveHelpers

open Limits

/-! Helpers on the underlying presheaf maps of `markedCurveFamilies`, following the private
helpers of `marked_curve_families/is_stack/global_projection.lean`. -/

variable (n : ℕ)

private lemma mcf_over {V : Scheme.{u}} {X Y : (markedCurveFamilies.{u} n).obj (.mk (op V))}
    (α : X ⟶ Y) :
    α.hom.iso.hom.1.left.hom ≫ Y.obj.of.space.hom.hom = X.obj.of.space.hom.hom :=
  congrArg InducedCategory.Hom.hom (Over.w α.hom.iso.hom.1)

private lemma mcf_map_fst {U V : Scheme.{u}} (g : V ⟶ U)
    {X Y : (markedCurveFamilies.{u} n).obj (.mk (op U))} (α : X ⟶ Y) :
    (((markedCurveFamilies.{u} n).map g.op.toLoc).toFunctor.map α).hom.iso.hom.1.left.hom ≫
        pullback.fst Y.obj.of.space.hom.hom (yoneda.map g) =
      pullback.fst X.obj.of.space.hom.hom (yoneda.map g) ≫ α.hom.iso.hom.1.left.hom :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma mcf_mapComp_left {T W V : Scheme.{u}} (u : W ⟶ T) (v : V ⟶ W)
    (G : (markedCurveFamilies.{u} n).obj (.mk (op T))) :
    ((((markedCurveFamilies.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamilies.{u} n).map u.op.toLoc).toFunctor.obj
        G).obj.of.space.hom.hom (yoneda.map v)) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) =
    pullback.fst G.obj.of.space.hom.hom (yoneda.map (v ≫ u)) := by
  have h1 : (((markedCurveFamilies.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamilies.{u} n).map u.op.toLoc).toFunctor.obj
        G).obj.of.space.hom.hom (yoneda.map v) =
      pullback.lift
        (pullback.fst G.obj.of.space.hom.hom (yoneda.map (v ≫ u)))
        (pullback.snd G.obj.of.space.hom.hom (yoneda.map (v ≫ u)) ≫ yoneda.map v)
        (by
          have h1 : yoneda.map v ≫ yoneda.map u = yoneda.map (v ≫ u) :=
            (yoneda.map_comp v u).symm
          exact (pullback.condition (f := G.obj.of.space.hom.hom)
            (g := yoneda.map (v ≫ u))).trans
            ((congrArg _ h1.symm).trans (Category.assoc _ _ _).symm)) :=
    pullback.lift_fst _ _ _
  exact (congrArg (· ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map u)) h1).trans
    (pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma mcf_mapComp'_hom_left {T W V : Scheme.{u}} (q' : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q') (e : u.op.toLoc ≫ v.op.toLoc = q'.op.toLoc)
    (G : (markedCurveFamilies.{u} n).obj (.mk (op T))) :
    ((((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q'.op.toLoc e).hom.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamilies.{u} n).map u.op.toLoc).toFunctor.obj
        G).obj.of.space.hom.hom (yoneda.map v)) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) =
      pullback.fst G.obj.of.space.hom.hom (yoneda.map q') := by
  subst hvu
  have he' : (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc (v ≫ u).op.toLoc
      e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom =
      (((markedCurveFamilies.{u} n).map₂Iso (eqToIso e.symm)).hom.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫
        (((markedCurveFamilies.{u} n).mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app
          G).hom.iso.hom.1.left.hom := rfl
  have hid : (((markedCurveFamilies.{u} n).map₂Iso (eqToIso e.symm)).hom.toNatTrans.app
      G).hom.iso.hom.1.left.hom = 𝟙 _ := by
    have h2 : eqToIso e.symm = Iso.refl (u.op.toLoc ≫ v.op.toLoc) := rfl
    have h1 : ((markedCurveFamilies.{u} n).map₂Iso (eqToIso e.symm)).hom = 𝟙 _ := by
      rw [h2]
      exact (markedCurveFamilies.{u} n).map₂_id (u.op.toLoc ≫ v.op.toLoc)
    rw [h1]
    rfl
  rw [he', hid, Category.id_comp]
  exact mcf_mapComp_left n u v G

set_option backward.isDefEq.respectTransparency false in
private lemma mcf_mapComp'_inv_left {T W V : Scheme.{u}} (q : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q) (e : u.op.toLoc ≫ v.op.toLoc = q.op.toLoc)
    (G : (markedCurveFamilies.{u} n).obj (.mk (op T))) :
    (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫ pullback.fst G.obj.of.space.hom.hom (yoneda.map q) =
    pullback.fst (((markedCurveFamilies.{u} n).map u.op.toLoc).toFunctor.obj
        G).obj.of.space.hom.hom (yoneda.map v) ≫
      pullback.fst G.obj.of.space.hom.hom (yoneda.map u) := by
  have hhom := mcf_mapComp'_hom_left n q u v hvu e G
  have hinv :
      (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
          G).hom.iso.hom.1.left.hom ≫
        (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc
          e).hom.toNatTrans.app G).hom.iso.hom.1.left.hom = 𝟙 _ := by
    have h1 :
        ((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv.toNatTrans.app
            G ≫
          ((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc
            e).hom.toNatTrans.app G = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app G)
        ((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).inv_hom_id
    exact congrArg (fun t => t.hom.iso.hom.1.left.hom) h1
  rw [← hhom, ← Category.assoc, ← Category.assoc, hinv, Category.id_comp]

/-- The comparison `(v ≫ u)^* G ≅ v^* u^* G` on total spaces, followed by the first projection,
is the canonical map into `u^* G`. -/
private lemma mcf_mapComp'_hom_fst {T W V : Scheme.{u}} (q : V ⟶ T) (u : W ⟶ T)
    (v : V ⟶ W) (hvu : v ≫ u = q) (e : u.op.toLoc ≫ v.op.toLoc = q.op.toLoc)
    (G : (markedCurveFamilies.{u} n).obj (.mk (op T))) :
    (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc e).hom.toNatTrans.app
        G).hom.iso.hom.1.left.hom ≫
      pullback.fst (((markedCurveFamilies.{u} n).map u.op.toLoc).toFunctor.obj
        G).obj.of.space.hom.hom (yoneda.map v) =
    pullback.lift (pullback.fst G.obj.of.space.hom.hom (yoneda.map q))
      (pullback.snd G.obj.of.space.hom.hom (yoneda.map q) ≫ yoneda.map v)
      (by erw [pullback.condition]; subst hvu; rw [Functor.map_comp]; exact (Category.assoc _ _ _).symm) := by
  apply pullback.hom_ext
  · exact (mcf_mapComp'_hom_left n q u v hvu e G).trans (pullback.lift_fst _ _ _).symm
  · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    have hc := pullback.condition (f := (((markedCurveFamilies.{u} n).map
      u.op.toLoc).toFunctor.obj G).obj.of.space.hom.hom) (g := yoneda.map v)
    have ho := mcf_over n (((markedCurveFamilies.{u} n).mapComp' u.op.toLoc v.op.toLoc
      q.op.toLoc e).hom.toNatTrans.app G)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map v) ho))

end MarkedCurveHelpers

set_option backward.isDefEq.respectTransparency false in
/-- A compatible family of local isomorphisms between the pullbacks of two fixed genus-zero
`n`-marked prestable curve families over `S` along the arrows of an fppf-covering sieve `R`
on `T` (a scheme over `S`) is induced by an isomorphism between their pullbacks to `T`, over
`T`. This is the existence (amalgamation) part of fppf descent for their isomorphism presheaf,
glued over the covered base `T`. -/
@[blueprint "marked_curve_families_prestack_glue"]
theorem markedCurveFamilies_prestack_glue (n : ℕ)
    {S : Scheme.{u}}
    {M N : (markedCurveFamilies.{u} n).obj (.mk (op S))}
    {T : Over S} (R : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (x : Presieve.FamilyOfElements
      ((markedCurveFamilies.{u} n).presheafHom M N) R.arrows)
    (hx : x.Compatible) :
    ∃ t : ((markedCurveFamilies.{u} n).presheafHom M N).obj (op T), x.IsAmalgamation t := by
  classical
  let MT := ((markedCurveFamilies.{u} n).map T.hom.op.toLoc).toFunctor.obj M
  let NT := ((markedCurveFamilies.{u} n).map T.hom.op.toLoc).toFunctor.obj N
  let R₀ : Sieve T.left := Sieve.overEquiv T R
  have hR₀ : R₀ ∈ Scheme.fppfTopology T.left := hR
  let fO : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left), Over.mk (f ≫ T.hom) ⟶ T :=
    fun Y f => Over.homMk f rfl
  have hfO : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left), R₀ f → R.arrows (fO f) :=
    fun Y f hf => (Sieve.overEquiv_iff R f).mp hf
  have hcmp : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left),
      T.hom.op.toLoc ≫ f.op.toLoc = (f ≫ T.hom).op.toLoc := fun Y f => rfl
  let mcf := markedCurveFamilies.{u} n
  -- the local isomorphism over `f`, between the base changes of `MT` and `NT`
  let φ' : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left), R₀ f →
      ((mcf.map f.op.toLoc).toFunctor.obj MT ⟶ (mcf.map f.op.toLoc).toFunctor.obj NT) :=
    fun Y f hf =>
      (mcf.mapComp' T.hom.op.toLoc f.op.toLoc (Over.mk (f ≫ T.hom)).hom.op.toLoc
        rfl).inv.toNatTrans.app M ≫
      (x (fO f) (hfO f hf) :
        (mcf.map (Over.mk (f ≫ T.hom)).hom.op.toLoc).toFunctor.obj M ⟶
          (mcf.map (Over.mk (f ≫ T.hom)).hom.op.toLoc).toFunctor.obj N) ≫
      (mcf.mapComp' T.hom.op.toLoc f.op.toLoc (Over.mk (f ≫ T.hom)).hom.op.toLoc
        rfl).hom.toNatTrans.app N
  let Φ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left), R₀ f →
      (Limits.pullback MT.obj.of.space.hom.hom (yoneda.map f) ⟶
        Limits.pullback NT.obj.of.space.hom.hom (yoneda.map f)) :=
    fun Y f hf => (φ' f hf).hom.iso.hom.1.left.hom
  have hP : Presieve.IsSheaf Scheme.fppfTopology MT.obj.of.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp MT.obj.of.space.left.property.isSheaf
  have hQ : Presieve.IsSheaf Scheme.fppfTopology NT.obj.of.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp NT.obj.of.space.left.property.isSheaf
  have hiso : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left) (hf : R₀ f), IsIso (Φ f hf) :=
    fun Y f hf => ⟨⟨(φ' f hf).hom.iso.inv.1.left.hom,
      (MarkedCurveFamily.comp_left_hom _ _).symm.trans
        ((congrArg (fun t => t.1.left.hom) (φ' f hf).hom.iso.hom_inv_id).trans
          (MarkedCurveFamily.id_left_hom _)),
      (MarkedCurveFamily.comp_left_hom _ _).symm.trans
        ((congrArg (fun t => t.1.left.hom) (φ' f hf).hom.iso.inv_hom_id).trans
          (MarkedCurveFamily.id_left_hom _))⟩⟩
  have hΦ : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left) (hf : R₀ f),
      Φ f hf ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
    fun Y f hf => mcf_over n (φ' f hf)
  have hcomp : ∀ ⦃Y Y' : Scheme.{u}⦄ (h : Y' ⟶ Y) (f : Y ⟶ T.left) (hf : R₀ f)
      (hf' : R₀ (h ≫ f)),
      Φ (h ≫ f) hf' ≫ Limits.pullback.fst NT.obj.of.space.hom.hom _ =
        Limits.pullback.lift (Limits.pullback.fst MT.obj.of.space.hom.hom (yoneda.map (h ≫ f)))
          (Limits.pullback.snd MT.obj.of.space.hom.hom (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by erw [Limits.pullback.condition]; rw [Functor.map_comp]; exact (Category.assoc _ _ _).symm) ≫
          Φ f hf ≫ Limits.pullback.fst NT.obj.of.space.hom.hom _ := by
    intro Y Y' h f hf hf'
    -- compatibility of the given family along `h`
    let gO : Over.mk ((h ≫ f) ≫ T.hom) ⟶ Over.mk (f ≫ T.hom) :=
      Over.homMk h (Category.assoc _ _ _).symm
    have hxc : ∀ {Z : Over S} (a b : Z ⟶ T) (e : a = b) (ha : R.arrows a) (hb : R.arrows b),
        x a ha = x b hb := by
      rintro Z a b rfl ha hb; rfl
    have hX : x (fO (h ≫ f)) (hfO (h ≫ f) hf') =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (x (fO f) (hfO f hf)) h
          (Over.mk ((h ≫ f) ≫ T.hom)).hom (Over.mk ((h ≫ f) ≫ T.hom)).hom
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm :=
      (hxc _ (gO ≫ fO f) (Over.OverMorphism.ext rfl) _ (R.downward_closed (hfO f hf) gO)).trans
        (hx.to_sieveCompatible (fO f) gO (hfO f hf))
    let qf := (Over.mk (f ≫ T.hom)).hom
    let qhf := (Over.mk ((h ≫ f) ≫ T.hom)).hom
    have hq : h ≫ qf = qhf := (Category.assoc _ _ _).symm
    let eA := (mcf.mapComp' T.hom.op.toLoc (h ≫ f).op.toLoc qhf.op.toLoc rfl).inv.toNatTrans.app M
    let eB := (mcf.mapComp' T.hom.op.toLoc (h ≫ f).op.toLoc qhf.op.toLoc rfl).hom.toNatTrans.app N
    let fA := (mcf.mapComp' T.hom.op.toLoc f.op.toLoc qf.op.toLoc rfl).inv.toNatTrans.app M
    let fB := (mcf.mapComp' T.hom.op.toLoc f.op.toLoc qf.op.toLoc rfl).hom.toNatTrans.app N
    have he : qf.op.toLoc ≫ h.op.toLoc = qhf.op.toLoc := by
      rw [← hq]; rfl
    let E1 := (mcf.mapComp' qf.op.toLoc h.op.toLoc qhf.op.toLoc he).hom.toNatTrans.app M
    let E2 := (mcf.mapComp' qf.op.toLoc h.op.toLoc qhf.op.toLoc he).inv.toNatTrans.app N
    let X := x (fO f) (hfO f hf)
    have h1 : Φ (h ≫ f) hf' = eA.hom.iso.hom.1.left.hom ≫ E1.hom.iso.hom.1.left.hom ≫
        ((mcf.map h.op.toLoc).toFunctor.map X).hom.iso.hom.1.left.hom ≫
        E2.hom.iso.hom.1.left.hom ≫ eB.hom.iso.hom.1.left.hom := by
      change (eA ≫ x (fO (h ≫ f)) (hfO (h ≫ f) hf') ≫ eB).hom.iso.hom.1.left.hom = _
      rw [hX]
      rfl
    have h2 : Φ f hf = fA.hom.iso.hom.1.left.hom ≫ X.hom.iso.hom.1.left.hom ≫
        fB.hom.iso.hom.1.left.hom := rfl
    have F1 := mcf_mapComp'_hom_left n qhf T.hom (h ≫ f) rfl rfl N
    have F2 := mcf_mapComp'_inv_left n qhf qf h hq he N
    have F3 := mcf_map_fst n h X
    have F4 := mcf_mapComp'_hom_fst n qhf qf h hq he M
    have F5 := mcf_mapComp'_hom_left n qf T.hom f rfl rfl N
    have F6 := mcf_mapComp'_inv_left n qhf T.hom (h ≫ f) rfl rfl M
    have F7 := mcf_mapComp'_inv_left n qf T.hom f rfl rfl M
    have O1 := mcf_over n eA
    have O2 := mcf_over n fA
    have K : eA.hom.iso.hom.1.left.hom ≫ E1.hom.iso.hom.1.left.hom ≫
        Limits.pullback.fst ((mcf.map qf.op.toLoc).toFunctor.obj M).obj.of.space.hom.hom
          (yoneda.map h) =
        Limits.pullback.lift (Limits.pullback.fst MT.obj.of.space.hom.hom (yoneda.map (h ≫ f)))
          (Limits.pullback.snd MT.obj.of.space.hom.hom (yoneda.map (h ≫ f)) ≫ yoneda.map h)
          (by erw [Limits.pullback.condition]; rw [Functor.map_comp];
              exact (Category.assoc _ _ _).symm) ≫ fA.hom.iso.hom.1.left.hom := by
      erw [F4]
      apply Limits.pullback.hom_ext
      · conv_rhs => erw [Category.assoc, F7, Limits.pullback.lift_fst_assoc]
        erw [Category.assoc, Limits.pullback.lift_fst, F6]
      · conv_rhs => erw [Category.assoc, O2, Limits.pullback.lift_snd]
        erw [Category.assoc, Limits.pullback.lift_snd, reassoc_of% O1]
        rfl
    have F1' := (Category.assoc _ _ _).symm.trans F1
    have F5' := (Category.assoc _ _ _).symm.trans F5
    have C1 := Limits.pullback.condition (f := NT.obj.of.space.hom.hom) (g := yoneda.map (h ≫ f))
    have C2 := Limits.pullback.condition (f := NT.obj.of.space.hom.hom) (g := yoneda.map f)
    apply Limits.pullback.hom_ext
    · rw [h1, h2]
      simp only [Category.assoc]
      erw [F1', F5', F2, reassoc_of% F3, reassoc_of% K]
      rfl
    · simp only [Category.assoc]
      erw [C1, reassoc_of% (hΦ (h ≫ f) hf'), C2, reassoc_of% (hΦ f hf),
        Limits.pullback.lift_snd_assoc, Functor.map_comp]
      simp only [Category.assoc]
  obtain ⟨ψ, hψq, hψ⟩ := glue_along_cover_iso MT.obj.of.space.hom.hom NT.obj.of.space.hom.hom
    hP hQ R₀ hR₀ Φ (hiso := hiso) hΦ hcomp
  -- the glued map carries the markings
  have hm : ∀ j, (MT.obj.of.marking j).hom ≫ ψ.hom = (NT.obj.of.marking j).hom := by
    intro j
    refine yoneda_hom_ext_of_cover hQ R₀ hR₀ fun Y f hf => ?_
    have a1 : (((mcf.map f.op.toLoc).toFunctor.obj MT).obj.of.marking j).hom ≫
        Limits.pullback.fst MT.obj.of.space.hom.hom (yoneda.map f) =
        yoneda.map f ≫ (MT.obj.of.marking j).hom := Limits.pullback.lift_fst _ _ _
    have a2 : (((mcf.map f.op.toLoc).toFunctor.obj NT).obj.of.marking j).hom ≫
        Limits.pullback.fst NT.obj.of.space.hom.hom (yoneda.map f) =
        yoneda.map f ≫ (NT.obj.of.marking j).hom := Limits.pullback.lift_fst _ _ _
    have a3 : (((mcf.map f.op.toLoc).toFunctor.obj MT).obj.of.marking j).hom ≫ Φ f hf =
        (((mcf.map f.op.toLoc).toFunctor.obj NT).obj.of.marking j).hom :=
      congrArg InducedCategory.Hom.hom ((φ' f hf).hom.iso.hom.2 j)
    rw [← Category.assoc, ← a1, Category.assoc, ← hψ f hf, ← Category.assoc, a3, a2]
  have hm' : ∀ j, (NT.obj.of.marking j).hom ≫ ψ.inv = (MT.obj.of.marking j).hom := by
    intro j
    rw [← hm, Category.assoc, ψ.hom_inv_id, Category.comp_id]
  let eiso : MT.obj.of ≅ NT.obj.of :=
    { hom := MarkedCurveFamily.homMk ψ.hom hψq hm
      inv := MarkedCurveFamily.homMk ψ.inv (by rw [Iso.inv_comp_eq, hψq]) hm'
      hom_inv_id := MarkedCurveFamily.hom_ext (by
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom]
        exact ψ.hom_inv_id)
      inv_hom_id := MarkedCurveFamily.hom_ext (by
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom]
        exact ψ.inv_hom_id) }
  let t : MT ⟶ NT := ObjectProperty.homMk (Core.isoMk eiso).hom
  have hxc : ∀ {Z : Over S} (a b : Z ⟶ T) (e : a = b) (ha : R.arrows a) (hb : R.arrows b),
      x a ha = x b hb := by
    rintro Z a b rfl ha hb; rfl
  -- the amalgamation property over the arrows `fO f`
  have key : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ T.left) (hf : R₀ f),
      ((markedCurveFamilies.{u} n).presheafHom M N).map (fO f).op t = x (fO f) (hfO f hf) := by
    intro Y f hf
    have hmap : (mcf.map f.op.toLoc).toFunctor.map t = φ' f hf := by
      apply ObjectProperty.hom_ext
      apply Core.hom_ext
      apply MarkedCurveFamily.hom_ext
      apply Limits.pullback.hom_ext
      · erw [mcf_map_fst n f t]
        exact (hψ f hf).symm
      · erw [mcf_over n ((mcf.map f.op.toLoc).toFunctor.map t)]
        exact (hΦ f hf).symm
    let e := mcf.mapComp' T.hom.op.toLoc f.op.toLoc (Over.mk (f ≫ T.hom)).hom.op.toLoc rfl
    have c1 : e.hom.toNatTrans.app M ≫ e.inv.toNatTrans.app M = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app M) e.hom_inv_id
    have c2 : e.hom.toNatTrans.app N ≫ e.inv.toNatTrans.app N = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app N) e.hom_inv_id
    change e.hom.toNatTrans.app M ≫ (mcf.map f.op.toLoc).toFunctor.map t ≫
      e.inv.toNatTrans.app N = _
    rw [hmap]
    simp only [φ', Category.assoc]
    rw [reassoc_of% c1, c2]
    exact Category.comp_id _
  refine ⟨t, ?_⟩
  intro Z g hg
  let f : Z.left ⟶ T.left := g.left
  let i : Z ⟶ Over.mk (f ≫ T.hom) := Over.homMk (𝟙 Z.left) (by simpa [f] using Over.w g)
  let j : Over.mk (f ≫ T.hom) ⟶ Z := Over.homMk (𝟙 Z.left) (by simp [f])
  have hig : i ≫ fO f = g := Over.OverMorphism.ext (by simp [i, fO, f])
  have hjg : j ≫ g = fO f := Over.OverMorphism.ext (by simp [j, fO, f])
  have hRf : R.arrows (fO f) := hjg ▸ R.downward_closed hg j
  have hf : R₀ f := (Sieve.overEquiv_iff R f).mpr hRf
  have hsc := hx.to_sieveCompatible (fO f) i hRf
  calc ((markedCurveFamilies.{u} n).presheafHom M N).map g.op t
      = ((markedCurveFamilies.{u} n).presheafHom M N).map (i ≫ fO f).op t := by rw [hig]
    _ = ((markedCurveFamilies.{u} n).presheafHom M N).map i.op
          (((markedCurveFamilies.{u} n).presheafHom M N).map (fO f).op t) := by
        rw [op_comp, Functor.map_comp]; rfl
    _ = ((markedCurveFamilies.{u} n).presheafHom M N).map i.op (x (fO f) hRf) := by
        rw [key f hf]
    _ = x (i ≫ fO f) (R.downward_closed hRf i) := hsc.symm
    _ = x g hg := hxc _ _ hig _ _

end HodgeAtoms.Stack
