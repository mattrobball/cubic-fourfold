module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

variable {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ T}
  {X : ι → SchemePresheaf.{u}} {π : ∀ i, X i ⟶ yoneda.obj (U i)}
  {φ : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k),
      g ≫ f i = h ≫ f k →
      (pullback (π i) (yoneda.map g) ⟶ pullback (π k) (yoneda.map h))}
  {hφ_snd : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k), φ V i k g h w ≫ pullback.snd _ _ = pullback.snd _ _}
  {hφ_nat : ∀ (V V' : Scheme.{u}) (r : V' ⟶ V) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k),
      φ V' i k (r ≫ g) (r ≫ h)
          ((Category.assoc r g (f i)).trans
            ((congrArg (r ≫ ·) w).trans (Category.assoc r h (f k)).symm)) ≫
          pullback.map (π k) (yoneda.map (r ≫ h)) (π k) (yoneda.map h) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Functor.map_comp yoneda r h)) =
        pullback.map (π i) (yoneda.map (r ≫ g)) (π i) (yoneda.map g) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Functor.map_comp yoneda r g)) ≫ φ V i k g h w}
  {hφ_id : ∀ (V : Scheme.{u}) (i : ι) (g : V ⟶ U i), φ V i i g g rfl = 𝟙 _}
  {hφ_comp : ∀ (V : Scheme.{u}) (i k l : ι) (g : V ⟶ U i) (h : V ⟶ U k) (e : V ⟶ U l)
      (w₁ : g ≫ f i = h ≫ f k) (w₂ : h ≫ f k = e ≫ f l),
      φ V i k g h w₁ ≫ φ V k l h e w₂ = φ V i l g e (w₁.trans w₂)}

/-- **Transport of an element along a glueing map `φ`, on elements.** Given `x` in `X i`
over `V` lying over `g : V ⟶ U i`, this is the element of `X k` over `h : V ⟶ U k` obtained
from `φ V i k g h w`: it sends the morphism `yoneda.obj V ⟶ X i` classified by `x` into the
presheaf pullback `pullback (π i) (yoneda.map g)`, applies `φ`, and projects to `X k`.
Following TauCeti `pseudofunctorOver.GlueSection.transportVal` in
`TauCeti/CategoryTheory/Sites/Descent/PseudofunctorSheafOver.lean` and Stacks Tag 04TR. -/
noncomputable def descentTransportElem {V : Scheme.{u}} {i k : ι} {g : V ⟶ U i}
    {h : V ⟶ U k} (w : g ≫ f i = h ≫ f k) (x : (X i).obj (op V))
    (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) : (X k).obj (op V) :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
    (by
      rw [yonedaEquiv_symm_naturality_right, hx]
      simp) ≫ φ V i k g h w ≫ pullback.fst _ _)

private theorem descentTransportElem_symm {V : Scheme.{u}} {i k : ι} {g : V ⟶ U i}
    {h : V ⟶ U k} (w : g ≫ f i = h ≫ f k) (x : (X i).obj (op V))
    (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    yonedaEquiv.symm (descentTransportElem (φ := φ) w x hx) =
      pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
        (by rw [yonedaEquiv_symm_naturality_right, hx]; simp) ≫ φ V i k g h w ≫
        pullback.fst _ _ :=
  Equiv.symm_apply_apply _ _

/-- Transport only depends on the element, not on the chosen proof that it lies over `g`. -/
@[blueprint "fppf_presheaf_descent_glue_transport_congr"]
theorem descentTransportElem_congr {V : Scheme.{u}} {i k : ι} {g : V ⟶ U i} {h : V ⟶ U k}
    (w : g ≫ f i = h ≫ f k) {y₁ y₂ : (X i).obj (op V)} (hyy : y₁ = y₂)
    (hy₁ : (π i).app (op V) y₁ = yonedaEquiv (yoneda.map g))
    (hy₂ : (π i).app (op V) y₂ = yonedaEquiv (yoneda.map g)) :
    descentTransportElem (φ := φ) w y₁ hy₁ = descentTransportElem (φ := φ) w y₂ hy₂ := by
  subst hyy
  rfl

/-- Transport only depends on the element and the morphisms `g`, `h`, not on the chosen
proofs. -/
@[blueprint "fppf_presheaf_descent_glue_transport_congr2"]
theorem descentTransportElem_congr₂ {V : Scheme.{u}} {i k : ι} {g₁ g₂ : V ⟶ U i}
    {h₁ h₂ : V ⟶ U k} (hg : g₁ = g₂) (hh : h₁ = h₂) {y₁ y₂ : (X i).obj (op V)}
    (hyy : y₁ = y₂)
    (hy₁ : (π i).app (op V) y₁ = yonedaEquiv (yoneda.map g₁))
    (hy₂ : (π i).app (op V) y₂ = yonedaEquiv (yoneda.map g₂))
    (w₁ : g₁ ≫ f i = h₁ ≫ f k) (w₂ : g₂ ≫ f i = h₂ ≫ f k) :
    descentTransportElem (φ := φ) w₁ y₁ hy₁ = descentTransportElem (φ := φ) w₂ y₂ hy₂ := by
  subst hg
  subst hh
  subst hyy
  rfl

/-- Restricting an element over `g` along `r` gives an element over `r ≫ g`. -/
theorem descentOver_map {V V' : Scheme.{u}} (r : V' ⟶ V) {i : ι} {g : V ⟶ U i}
    (x : (X i).obj (op V)) (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    (π i).app (op V') ((X i).map r.op x) = yonedaEquiv (yoneda.map (r ≫ g)) := by
  rw [NatTrans.naturality_apply (π i) r.op x, hx,
    yonedaEquiv_naturality' (yoneda.map g) r.op]
  simp

include hφ_snd in
/-- The transported element lies over `h`: this is `hφ_snd` on elements. -/
@[blueprint "fppf_presheaf_descent_glue_transport_over"]
theorem descentTransportElem_over {V : Scheme.{u}} {i k : ι} {g : V ⟶ U i} {h : V ⟶ U k}
    (w : g ≫ f i = h ≫ f k) (x : (X i).obj (op V))
    (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    (π k).app (op V) (descentTransportElem (φ := φ) w x hx) = yonedaEquiv (yoneda.map h) := by
  set L : yoneda.obj V ⟶ pullback (π i) (yoneda.map g) := pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
    (by rw [yonedaEquiv_symm_naturality_right, hx]; simp) with hL
  have e := descentTransportElem_symm (φ := φ) w x hx
  rw [← hL] at e
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_naturality_right, e]
  calc (L ≫ φ V i k g h w ≫ pullback.fst _ _) ≫ π k
      = L ≫ (φ V i k g h w ≫ pullback.snd _ _) ≫ yoneda.map h := by
        simp only [Category.assoc, pullback.condition]
    _ = L ≫ pullback.snd _ _ ≫ yoneda.map h := by
        rw [hφ_snd V i k g h w]
    _ = yoneda.map h := by simp [hL]

include hφ_nat in
/-- Transport commutes with restriction along `r : V' ⟶ V`: this is `hφ_nat` on elements. -/
@[blueprint "fppf_presheaf_descent_glue_transport_nat"]
theorem descentTransportElem_nat {V V' : Scheme.{u}} (r : V' ⟶ V) {i k : ι} {g : V ⟶ U i}
    {h : V ⟶ U k} (w : g ≫ f i = h ≫ f k) (x : (X i).obj (op V))
    (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g))
    (hx' : (π i).app (op V') ((X i).map r.op x) = yonedaEquiv (yoneda.map (r ≫ g))) :
    descentTransportElem (φ := φ)
        (w := (Category.assoc r g (f i)).trans
          ((congrArg (r ≫ ·) w).trans (Category.assoc r h (f k)).symm))
        ((X i).map r.op x) hx' =
      (X k).map r.op (descentTransportElem (φ := φ) w x hx) := by
  set L' : yoneda.obj V' ⟶ pullback (π i) (yoneda.map (r ≫ g)) := pullback.lift (yonedaEquiv.symm ((X i).map r.op x)) (𝟙 (yoneda.obj V'))
    (by rw [yonedaEquiv_symm_naturality_right, hx']; simp) with hL'
  set L : yoneda.obj V ⟶ pullback (π i) (yoneda.map g) := pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
    (by rw [yonedaEquiv_symm_naturality_right, hx]; simp) with hL
  have key : L' ≫ pullback.map (π i) (yoneda.map (r ≫ g)) (π i) (yoneda.map g) (𝟙 _)
        (yoneda.map r) (𝟙 _) (by simp) (by simp) =
      yoneda.map r.op.unop ≫ L := by
    rw [hL', hL]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id]
      exact yonedaEquiv_symm_map r.op x
    · simp [pullback.lift_snd]
  have e1 := descentTransportElem_symm (φ := φ)
    (show (r ≫ g) ≫ f i = (r ≫ h) ≫ f k from by rw [Category.assoc, Category.assoc, w])
    ((X i).map r.op x) hx'
  rw [← hL'] at e1
  have e2 := descentTransportElem_symm (φ := φ) w x hx
  rw [← hL] at e2
  apply yonedaEquiv.symm.injective
  rw [e1, yonedaEquiv_symm_map, e2]
  simp only [← Category.assoc]
  rw [← key]
  simp only [Category.assoc]
  rw [← (reassoc_of% (hφ_nat V V' r i k g h w)) (pullback.fst _ _)]
  simp [pullback.lift_fst]

include hφ_id in
/-- Transport along the diagonal (`g = h`) is the identity: this is `hφ_id` on elements. -/
@[blueprint "fppf_presheaf_descent_glue_transport_id"]
theorem descentTransportElem_id {V : Scheme.{u}} {i : ι} {g : V ⟶ U i}
    (x : (X i).obj (op V)) (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := rfl) x hx = x := by
  apply yonedaEquiv.symm.injective
  rw [descentTransportElem_symm, hφ_id V i g]
  simp

include hφ_snd hφ_comp in
/-- Transport satisfies the cocycle identity: this is `hφ_comp` on elements. -/
@[blueprint "fppf_presheaf_descent_glue_transport_comp"]
theorem descentTransportElem_comp {V : Scheme.{u}} {i k l : ι} {g : V ⟶ U i} {h : V ⟶ U k}
    {e : V ⟶ U l} (w₁ : g ≫ f i = h ≫ f k) (w₂ : h ≫ f k = e ≫ f l)
    (x : (X i).obj (op V)) (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    descentTransportElem (φ := φ) w₂ (descentTransportElem (φ := φ) w₁ x hx)
        (descentTransportElem_over (hφ_snd := hφ_snd) w₁ x hx) =
      descentTransportElem (φ := φ) (w₁.trans w₂) x hx := by
  set L : yoneda.obj V ⟶ pullback (π i) (yoneda.map g) := pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
    (by rw [yonedaEquiv_symm_naturality_right, hx]; simp) with hL
  have hL2 : pullback.lift (yonedaEquiv.symm (descentTransportElem (φ := φ) w₁ x hx))
        (𝟙 (yoneda.obj V))
        (by rw [yonedaEquiv_symm_naturality_right,
          descentTransportElem_over (hφ_snd := hφ_snd) w₁ x hx]; simp) =
      L ≫ φ V i k g h w₁ := by
    rw [hL]
    apply pullback.hom_ext
    · simp [descentTransportElem_symm]
    · simp only [Category.assoc, hφ_snd V i k g h w₁, pullback.lift_snd, Category.id_comp]
  have eouter := descentTransportElem_symm (φ := φ) w₂ (descentTransportElem (φ := φ) w₁ x hx)
    (descentTransportElem_over (hφ_snd := hφ_snd) w₁ x hx)
  have e2 := descentTransportElem_symm (φ := φ) (w₁.trans w₂) x hx
  rw [← hL] at e2
  apply yonedaEquiv.symm.injective
  rw [eouter, hL2, e2]
  simp only [Category.assoc, (reassoc_of% (hφ_comp V i k l g h e w₁ w₂)) (pullback.fst _ _)]

/-- Transport is classified by the lift into the presheaf pullback followed by `φ`. -/
@[blueprint "fppf_presheaf_descent_glue_transport_eq"]
theorem descentTransportElem_eq {V : Scheme.{u}} {i k : ι} {g : V ⟶ U i} {h : V ⟶ U k}
    (w : g ≫ f i = h ≫ f k) (x : (X i).obj (op V))
    (hx : (π i).app (op V) x = yonedaEquiv (yoneda.map g)) :
    descentTransportElem (φ := φ) w x hx =
      yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj V))
        (by rw [yonedaEquiv_symm_naturality_right, hx]; simp) ≫ φ V i k g h w ≫
        pullback.fst _ _) := by
  apply yonedaEquiv.symm.injective
  rw [descentTransportElem_symm]
  exact (Equiv.symm_apply_apply yonedaEquiv _).symm


end HodgeAtoms.Stack
