module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.CategoryTheory.Thin
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Descent of morphisms along quotient maps of schemes

A morphism `r : Z ⟶ Y` of schemes that is a topological quotient map and injective on functions is
a categorical quotient for the morphisms that are constant on its fibres and whose pullbacks of
functions come from `Y`. Two such quotients with the same fibres and the same functions are
isomorphic. The conditions pass to the restriction of a morphism to an open subset of the target.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- A ring homomorphism whose values lie in the image of an injective homomorphism factors through
it. -/
private theorem exists_lift_of_injective {A B C : CommRingCat.{u}} (f : A ⟶ C) (i : B ⟶ C)
    (hi : Function.Injective i) (h : ∀ a, ∃ b, i b = f a) : ∃ g : A ⟶ B, g ≫ i = f := by
  refine ⟨CommRingCat.ofHom
    { toFun := fun a => (h a).choose
      map_one' := hi ?_
      map_mul' := fun a b => hi ?_
      map_zero' := hi ?_
      map_add' := fun a b => hi ?_ }, ?_⟩
  · rw [(h 1).choose_spec, map_one, map_one]
  · rw [(h (a * b)).choose_spec, map_mul, map_mul, (h a).choose_spec, (h b).choose_spec]
  · rw [(h 0).choose_spec, map_zero, map_zero]
  · rw [(h (a + b)).choose_spec, map_add, map_add, (h a).choose_spec, (h b).choose_spec]
  · ext a
    exact (h a).choose_spec

/-- Descent of a morphism of locally ringed spaces along a topological quotient map that is
injective on functions. -/
private theorem exists_comp_eq_of_isQuotientMap_lrs {X Y Z : LocallyRingedSpace.{u}} (c : X ⟶ Y)
    (hq : Topology.IsQuotientMap c.base) (hinj : ∀ U, Function.Injective (c.c.app U)) (h : X ⟶ Z)
    (hh : Function.FactorsThrough h.base c.base)
    (hr : ∀ (W : Opens Z) (U : Opens Y)
      (hU : (Opens.map c.base).obj U ≤ (Opens.map h.base).obj W) (s : Z.presheaf.obj (op W)),
      ∃ t : Y.presheaf.obj (op U), c.c.app (op U) t =
        X.presheaf.map (homOfLE hU).op (h.c.app (op W) s)) :
    ∃ g : Y ⟶ Z, c ≫ g = h := by
  let b : Y.toTopCat ⟶ Z.toTopCat := TopCat.ofHom (hq.lift h.base.hom hh)
  have hb : c.base ≫ b = h.base := by
    ext x
    exact congr($(hq.lift_comp h.base.hom hh) x)
  have hle : ∀ W : Opens Z,
      (Opens.map c.base).obj ((Opens.map b).obj W) ≤ (Opens.map h.base).obj W := by
    intro W x hx
    simpa [← hb] using hx
  have hm : ∀ U, Mono (c.c.app U) := fun U => ConcreteCategory.mono_of_injective _ (hinj U)
  have hL : ∀ W : (Opens Z)ᵒᵖ, ∃ L : Z.presheaf.obj W ⟶
      Y.presheaf.obj (op ((Opens.map b).obj W.unop)),
      L ≫ c.c.app (op ((Opens.map b).obj W.unop)) =
        h.c.app W ≫ X.presheaf.map (homOfLE (hle W.unop)).op := fun W =>
    exists_lift_of_injective _ _ (hinj _) fun s => hr W.unop _ (hle W.unop) s
  choose L hL using hL
  let g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace :=
    { base := b
      c :=
        { app := L
          naturality := fun W W' i => by
            rw [← cancel_mono (c.c.app _)]
            have h1 := c.c.naturality ((Opens.map b).op.map i)
            have h2 := h.c.naturality i
            have e1 : (Z.presheaf.map i ≫ L W') ≫ c.c.app (op ((Opens.map b).obj W'.unop)) =
                h.c.app W ≫ X.presheaf.map ((Opens.map h.base).op.map i) ≫
                  X.presheaf.map (homOfLE (hle W'.unop)).op := by
              rw [Category.assoc, hL, ← Category.assoc, ← Category.assoc]
              exact congrArg (fun k => k ≫ X.presheaf.map (homOfLE (hle W'.unop)).op) h2
            have e2 : (L W ≫ Y.presheaf.map ((Opens.map b).op.map i)) ≫
                c.c.app (op ((Opens.map b).obj W'.unop)) =
                h.c.app W ≫ X.presheaf.map (homOfLE (hle W.unop)).op ≫
                  X.presheaf.map ((Opens.map c.base).op.map ((Opens.map b).op.map i)) := by
              rw [Category.assoc, ← Category.assoc (h.c.app W), ← hL, Category.assoc]
              exact congrArg (fun k => L W ≫ k) h1
            refine e1.trans (Eq.trans ?_ e2.symm)
            rw [← Functor.map_comp, ← Functor.map_comp]
            rfl } }
  have hg : c.toHom ≫ g = h.toHom := by
    refine PresheafedSpace.ext_of_app hb fun W => ?_
    have h1 : (c.toHom ≫ g).c.app (op W) =
        h.c.app (op W) ≫ X.presheaf.map (homOfLE (hle W)).op := by
      rw [PresheafedSpace.comp_c_app]
      exact hL (op W)
    rw [h1]
    exact Functor.comp_map_comp_map_eq_self _ _ _
  exact ⟨⟨g, fun y => by
    obtain ⟨x, hx⟩ := hq.surjective y
    exact LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq c g h hg hx⟩,
    LocallyRingedSpace.Hom.ext' hg⟩

/-- Let `r : Z ⟶ Y` be a topological quotient map that is injective on functions. A morphism `h`
that is constant on the fibres of `r` and whose pullbacks of functions come from `Y` factors
through `r`. -/
theorem exists_comp_eq_of_isQuotientMap {Z Y T : Scheme.{u}} (r : Z ⟶ Y)
    (hq : Topology.IsQuotientMap r) (hinj : ∀ U, Function.Injective (r.app U)) (h : Z ⟶ T)
    (hh : Function.FactorsThrough h r)
    (hr : ∀ (W : T.Opens) (U : Y.Opens) (hU : r ⁻¹ᵁ U ≤ h ⁻¹ᵁ W) (s : Γ(T, W)),
      ∃ t, r.app U t = h.appLE W (r ⁻¹ᵁ U) hU s) : ∃ g : Y ⟶ T, r ≫ g = h := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_isQuotientMap_lrs r.toLRSHom hq (fun U => hinj U.unop)
    h.toLRSHom hh hr
  exact ⟨⟨g⟩, Scheme.Hom.ext' hg⟩

/-- Two morphisms from `Z` that are topological quotient maps, injective on functions, with the same
fibres and the same functions have isomorphic targets. -/
theorem exists_iso_of_isQuotientMap {Z Y₁ Y₂ : Scheme.{u}} (r₁ : Z ⟶ Y₁) (r₂ : Z ⟶ Y₂)
    (hq₁ : Topology.IsQuotientMap r₁) (hq₂ : Topology.IsQuotientMap r₂)
    (hinj₁ : ∀ U, Function.Injective (r₁.app U)) (hinj₂ : ∀ U, Function.Injective (r₂.app U))
    (h₁ : ∀ (W : Y₂.Opens) (U : Y₁.Opens) (hU : r₁ ⁻¹ᵁ U ≤ r₂ ⁻¹ᵁ W) (s : Γ(Y₂, W)),
      ∃ t, r₁.app U t = r₂.appLE W (r₁ ⁻¹ᵁ U) hU s)
    (h₂ : ∀ (W : Y₁.Opens) (U : Y₂.Opens) (hU : r₂ ⁻¹ᵁ U ≤ r₁ ⁻¹ᵁ W) (s : Γ(Y₁, W)),
      ∃ t, r₂.app U t = r₁.appLE W (r₂ ⁻¹ᵁ U) hU s)
    (hf : ∀ x y, r₁ x = r₁ y ↔ r₂ x = r₂ y) : ∃ e : Y₁ ≅ Y₂, r₁ ≫ e.hom = r₂ := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_isQuotientMap r₁ hq₁ hinj₁ r₂
    (fun x y h => (hf x y).1 h) h₁
  obtain ⟨k, hk⟩ := exists_comp_eq_of_isQuotientMap r₂ hq₂ hinj₂ r₁
    (fun x y h => (hf x y).2 h) h₂
  have hs₁ : Surjective r₁ := ⟨hq₁.surjective⟩
  have hs₂ : Surjective r₂ := ⟨hq₂.surjective⟩
  have he₁ : Epi r₁ := Scheme.Hom.epi_of_surjective_of_app_injective r₁ hinj₁
  have he₂ : Epi r₂ := Scheme.Hom.epi_of_surjective_of_app_injective r₂ hinj₂
  refine ⟨⟨g, k, ?_, ?_⟩, hg⟩
  · rw [← cancel_epi r₁, ← Category.assoc, hg, hk, Category.comp_id]
  · rw [← cancel_epi r₂, ← Category.assoc, hk, hg, Category.comp_id]

/-- Pullback along an open immersion `j` from an open contained in its image to the preimage is
bijective on functions. -/
theorem appLE_bijective_of_isOpenImmersion {Z X : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j]
    {E : X.Opens} {F : Z.Opens} (hF : F ≤ j ⁻¹ᵁ E) (hE : ∀ x ∈ E, ∃ z ∈ F, j z = x) :
    Function.Bijective (j.appLE E F hF) := by
  obtain rfl : E = j ''ᵁ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hE x hx
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hF hz
  rw [← Scheme.Hom.appIso_hom']
  exact ConcreteCategory.bijective_of_isIso _

/-- The pullbacks of functions along equal morphisms are equal. -/
theorem appLE_congr_hom {A C : Scheme.{u}} {f g : A ⟶ C} (e : f = g) {E : C.Opens}
    {F : A.Opens} (hf : F ≤ f ⁻¹ᵁ E) (hg : F ≤ g ⁻¹ᵁ E) : f.appLE E F hf = g.appLE E F hg := by
  subst e
  rfl

section Square

variable {Z O X Q : Scheme.{u}} (r : Z ⟶ O) (i : O ⟶ Q) (j : Z ⟶ X) (p : X ⟶ Q)
  [IsOpenImmersion i] [IsOpenImmersion j] (w : r ≫ i = j ≫ p)
  (hj : ∀ x, p x ∈ Set.range i → x ∈ Set.range j)

include w in
/-- The square of schemes commutes on points. -/
private theorem square_apply (z : Z) : i (r z) = p (j z) :=
  congrArg (fun k : Z ⟶ Q => k z) w

include w hj in
/-- The restriction of a topological quotient map to an open subset of the target is a quotient
map. -/
theorem isQuotientMap_of_square (hp : Topology.IsQuotientMap p) : Topology.IsQuotientMap r := by
  have hw := square_apply r i j p w
  have hi := i.isOpenEmbedding
  rw [Topology.isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U =>
    ⟨fun hU => ?_, fun hU => hU.preimage r.continuous⟩, fun o => ?_⟩
  · have h1 : p ⁻¹' (i '' U) = j '' (r ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨o, ho, hx⟩
        obtain ⟨z, rfl⟩ := hj x ⟨o, hx⟩
        refine ⟨z, ?_, rfl⟩
        change r z ∈ U
        rwa [hi.injective ((hw z).trans hx.symm)]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨r z, hz, hw z⟩
    have h2 : IsOpen (i '' U) := by
      rw [← hp.isOpen_preimage, h1]
      exact j.isOpenEmbedding.isOpenMap _ hU
    have h3 := h2.preimage i.continuous
    rwa [Set.preimage_image_eq _ hi.injective] at h3
  · obtain ⟨x, hx⟩ := hp.surjective (i o)
    obtain ⟨z, rfl⟩ := hj x ⟨o, hx.symm⟩
    exact ⟨z, hi.injective ((hw z).trans hx)⟩

include w in
/-- The preimage under `r` of an open lies over the preimage under `p` of its image. -/
theorem preimage_le_of_square (U : O.Opens) : r ⁻¹ᵁ U ≤ j ⁻¹ᵁ p ⁻¹ᵁ i ''ᵁ U := by
  intro z hz
  exact ⟨r z, hz, square_apply r i j p w z⟩

include hj in
/-- Pullback along `j` identifies the functions on the preimage under `p` of an open of the target
with those on its preimage under `r`. -/
theorem appLE_bijective_of_square (U : O.Opens) :
    Function.Bijective (j.appLE (p ⁻¹ᵁ i ''ᵁ U) (r ⁻¹ᵁ U) (preimage_le_of_square r i j p w U)) := by
  refine appLE_bijective_of_isOpenImmersion j _ ?_
  rintro x ⟨o, ho, hx⟩
  obtain ⟨z, rfl⟩ := hj x ⟨o, hx⟩
  refine ⟨z, ?_, rfl⟩
  change r z ∈ U
  rwa [i.isOpenEmbedding.injective ((square_apply r i j p w z).trans hx.symm)]

/-- Pullback along `r` of the pullback along `i` is pullback along `j` of the pullback along
`p`. -/
private theorem app_appLE_of_square (U : O.Opens) (t : Γ(Q, i ''ᵁ U)) (hU : U ≤ i ⁻¹ᵁ i ''ᵁ U) :
    r.app U (i.appLE (i ''ᵁ U) U hU t) =
      j.appLE (p ⁻¹ᵁ i ''ᵁ U) (r ⁻¹ᵁ U) (preimage_le_of_square r i j p w U)
        (p.app (i ''ᵁ U) t) := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom (appLE_congr_hom w _ _) t

include w hj in
/-- Injectivity on functions passes to the restriction to an open subset of the target. -/
theorem app_injective_of_square (hinj : ∀ E, Function.Injective (p.app E)) (U : O.Opens) :
    Function.Injective (r.app U) := by
  have hU : U ≤ i ⁻¹ᵁ i ''ᵁ U := (i.preimage_image_eq U).ge
  have hb := appLE_bijective_of_isOpenImmersion i hU (by
    rintro _ ⟨o, ho, rfl⟩
    exact ⟨o, ho, rfl⟩)
  intro s₁ s₂ h
  obtain ⟨t₁, rfl⟩ := hb.2 s₁
  obtain ⟨t₂, rfl⟩ := hb.2 s₂
  rw [app_appLE_of_square r i j p w U t₁ hU, app_appLE_of_square r i j p w U t₂ hU] at h
  rw [hinj _ ((appLE_bijective_of_square r i j p w hj U).1 h)]

/-- A function on the preimage of an open under `r` comes from this open if the corresponding
function for `p` comes from the target of `p`. -/
theorem exists_app_eq_of_square (U : O.Opens) (s : Γ(X, p ⁻¹ᵁ i ''ᵁ U))
    (hs : ∃ t, p.app (i ''ᵁ U) t = s) :
    ∃ t, r.app U t =
      j.appLE (p ⁻¹ᵁ i ''ᵁ U) (r ⁻¹ᵁ U) (preimage_le_of_square r i j p w U) s := by
  obtain ⟨t, rfl⟩ := hs
  exact ⟨_, app_appLE_of_square r i j p w U t (i.preimage_image_eq U).ge⟩

end Square

end HodgeAtoms
