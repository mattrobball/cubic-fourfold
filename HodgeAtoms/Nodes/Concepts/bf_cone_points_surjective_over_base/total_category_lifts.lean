module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.InducedTopology

/-!
# Lifting morphisms in the total category of a pseudofunctor in groupoids

Let `F` be a pseudofunctor on `𝒮` whose fibres are groupoids. A factorization of the base of a
morphism lifts to the total category. Hence morphisms over isomorphisms are isomorphisms, and a
covering sieve for the topology of the total category has a covering image.
-/

public section

open CategoryTheory Opposite CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v₁ u₁ v₂ u₂

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]
  {F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v₂, u₂}}

set_option backward.isDefEq.respectTransparency false in
/-- A factorization of the base of a morphism `a : W ⟶ Z` through the base of `g : Y ⟶ Z` lifts to
a factorization of `a` through `g`. -/
theorem totalCategory_exists_lift (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    {W Y Z : CoGrothendieck F} (a : W ⟶ Z) (g : Y ⟶ Z) (f : W.base ⟶ Y.base)
    (h : f ≫ g.base = a.base) : ∃ b : W ⟶ Y, b.base = f ∧ b ≫ g = a := by
  let := hF (op W.base)
  let k := (F.map f.op.toLoc).toFunctor.map g.fiber
  let t := (F.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
  have e : (F.map a.base.op.toLoc).toFunctor.obj Z.fiber =
      (F.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
  let b : W ⟶ Y := ⟨f, a.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
  refine ⟨b, rfl, ?_⟩
  apply CoGrothendieck.Hom.ext _ _ h
  dsimp [b, k, t]
  simp

/-- A morphism of the total category over an isomorphism is an isomorphism. -/
theorem totalCategory_isIso_of_isIso_base (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    {Y Z : CoGrothendieck F} (g : Y ⟶ Z) (hg : IsIso g.base) : IsIso g := by
  obtain ⟨s, hs, hsg⟩ := totalCategory_exists_lift hF (𝟙 Z) g (inv g.base) (IsIso.inv_hom_id _)
  have hsb : IsIso s.base := by rw [hs]; infer_instance
  obtain ⟨t, -, hts⟩ := totalCategory_exists_lift hF (𝟙 Y) s (inv s.base) (IsIso.inv_hom_id _)
  have htg : t = g := by
    rw [← Category.comp_id t, ← hsg, ← Category.assoc, hts, Category.id_comp]
  exact ⟨s, htg ▸ hts, hsg⟩

/-- A sieve in the total category whose image in the base contains the identity is maximal. -/
theorem totalCategory_sieve_eq_top (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    {U : CoGrothendieck F} (S : Sieve U)
    (hS : (S.functorPushforward (CoGrothendieck.forget F)).arrows (𝟙 U.base)) : S = ⊤ := by
  obtain ⟨Z, f, h, hf, hh⟩ := hS
  obtain ⟨b, -, hb⟩ := totalCategory_exists_lift hF (𝟙 U) f h hh.symm
  exact Sieve.id_mem_iff_eq_top.mp (hb ▸ S.downward_closed hf b)

/-- The image in the base of a covering sieve for the topology of the total category restricted
from the base is covering. -/
theorem totalCategory_functorPushforward_mem (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    (J : GrothendieckTopology 𝒮) {U : CoGrothendieck F} {S : Sieve U}
    (hS : S ∈ (CoGrothendieck.forget F).restrictedTopology J U) :
    S.functorPushforward (CoGrothendieck.forget F) ∈ J U.base := by
  let p := CoGrothendieck.forget F
  have hpull : ∀ {W Z : CoGrothendieck F} (T : Sieve W) (f : Z ⟶ W),
      (T.functorPushforward p).pullback f.base ≤ (T.pullback f).functorPushforward p := by
    rintro W Z T f W' g ⟨V, a, c, ha, hc⟩
    let Z' : CoGrothendieck F := ⟨W', (F.map g.op.toLoc).toFunctor.obj Z.fiber⟩
    let g' : Z' ⟶ Z := ⟨g, 𝟙 _⟩
    obtain ⟨d, -, hd⟩ := totalCategory_exists_lift hF (g' ≫ f) a c hc.symm
    exact ⟨Z', g', 𝟙 W', show T.arrows (g' ≫ f) from hd ▸ T.downward_closed ha d,
      (Category.id_comp g).symm⟩
  have hS' : S ∈ (Precoverage.comap p J.toPrecoverage).toGrothendieck U := hS
  clear hS
  induction hS' with
  | of W R hR =>
    rw [← Sieve.generate_map_eq_functorPushforward]
    exact (GrothendieckTopology.mem_toPrecoverage_iff J _).1 hR
  | top W =>
    refine J.superset_covering (fun Z g _ => ?_) (J.top_mem _)
    exact ⟨W, 𝟙 W, g, trivial, (Category.comp_id g).symm⟩
  | pullback W T hT Z f ih => exact J.superset_covering (hpull T f) (J.pullback_stable f.base ih)
  | transitive W T R hT hcond ihT ihcond =>
    refine J.transitive ihT (R.functorPushforward p) ?_
    rintro Z g ⟨V, a, c, ha, rfl⟩
    refine J.superset_covering ?_ (J.pullback_stable c (ihcond ha))
    rintro Z' g' ⟨V', a', c', ha', hc'⟩
    refine ⟨V', a' ≫ a, c', ha', ?_⟩
    calc g' ≫ c ≫ a.base = (g' ≫ c) ≫ a.base := (Category.assoc _ _ _).symm
      _ = (c' ≫ a'.base) ≫ a.base := congrArg (· ≫ a.base) hc'
      _ = c' ≫ a'.base ≫ a.base := Category.assoc _ _ _

/-- Two objects of a fibre joined by a morphism of the total category over the identity are
isomorphic. -/
theorem totalCategory_nonempty_iso_of_base_eq_id (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    {S : 𝒮} {a b : F.obj ⟨op S⟩} (f : (⟨S, a⟩ : CoGrothendieck F) ⟶ ⟨S, b⟩)
    (hf : f.base = 𝟙 S) : Nonempty (a ≅ b) := by
  obtain ⟨φ, u⟩ := f
  obtain rfl : φ = 𝟙 S := hf
  have hu : IsIso u := (hF (op S)).all_isIso u
  exact ⟨@asIso _ _ _ _ u hu ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).app b⟩

end HodgeAtoms.Stack
