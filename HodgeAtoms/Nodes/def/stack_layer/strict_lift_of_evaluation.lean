module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

/-! # Lifting data from an evaluation functor

A lift to the total category of a strict diagram `K` is determined by its values under an
evaluation functor whose arrows can be filled uniquely. The identity and composition laws then
follow by uniqueness. -/

public section

open CategoryTheory Opposite

universe w w' v v' v₁ v₂ u u' u₁ u₂

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (K : Cᵒᵖ ⥤ Cat.{w, w'}) {D : Type u'} [Category.{v'} D]
  (β : D ⥤ C) {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B] (p : E ⥤ B)

/-- Evaluation functors on the fibres of `K` along `β`, with values in a category `E` over `B`:
restriction along an arrow of `D` is compared by a natural map, and an arrow out of an evaluated
point fills uniquely to an arrow of the fibre. -/
@[blueprint "strict_diagram_evaluation"]
structure StrictEvaluation where
  /-- The evaluation functor on the fibre over `β d`. -/
  ev : ∀ d, K.obj (op (β.obj d)) ⥤ E
  /-- The common image in `B` of the evaluated points. -/
  base : D → B
  base_eq : ∀ d x, p.obj ((ev d).obj x) = base d
  fill : ∀ (d) {x y : K.obj (op (β.obj d))} {e : E} (a : e ⟶ (ev d).obj x)
    (b : e ⟶ (ev d).obj y),
    p.map a ≫ eqToHom ((base_eq d x).trans (base_eq d y).symm) = p.map b →
      ∃! ξ : x ⟶ y, a ≫ (ev d).map ξ = b
  /-- Evaluation compared with evaluation after restriction. -/
  θ : ∀ {a b : D} (f : a ⟶ b) (x : K.obj (op (β.obj b))),
    (ev b).obj x ⟶ (ev a).obj ((K.map (β.map f).op).toFunctor.obj x)
  θ_nat : ∀ {a b : D} (f : a ⟶ b) {x y : K.obj (op (β.obj b))} (ξ : x ⟶ y),
    (ev b).map ξ ≫ θ f y = θ f x ≫ (ev a).map ((K.map (β.map f).op).toFunctor.map ξ)
  id_obj : ∀ (a) (x : K.obj (op (β.obj a))), (K.map (β.map (𝟙 a)).op).toFunctor.obj x = x
  θ_id : ∀ (a) (x : K.obj (op (β.obj a))),
    θ (𝟙 a) x = eqToHom (congrArg (ev a).obj (id_obj a x).symm)
  comp_obj : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : K.obj (op (β.obj c))),
    (K.map (β.map f).op).toFunctor.obj ((K.map (β.map g).op).toFunctor.obj x) =
      (K.map (β.map (f ≫ g)).op).toFunctor.obj x
  θ_comp : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : K.obj (op (β.obj c))),
    θ (f ≫ g) x = θ g x ≫ θ f _ ≫ eqToHom (congrArg (ev a).obj (comp_obj f g x))

namespace StrictEvaluation

variable {K β p} (V : StrictEvaluation K β p) (s : Dᵒᵖ ⥤ E) (pt : ∀ d, K.obj (op (β.obj d)))
  (ι : ∀ d, (V.ev d).obj (pt d) ≅ s.obj (op d))
  (hs : ∀ {a b : D} (f : a ⟶ b),
    p.map ((ι b).hom ≫ s.map f.op ≫ (ι a).inv) ≫
      eqToHom ((V.base_eq a _).trans (V.base_eq a _).symm) = p.map (V.θ f (pt b)))

include hs in
/-- The arrow of the fibre with prescribed evaluation. -/
private theorem exists_hom {a b : D} (f : a ⟶ b) :
    ∃! ξ : pt a ⟶ (K.map (β.map f).op).toFunctor.obj (pt b),
      ((ι b).hom ≫ s.map f.op ≫ (ι a).inv) ≫ (V.ev a).map ξ = V.θ f (pt b) :=
  V.fill a _ _ (hs f)

include hs in
/-- Points whose evaluations form a functor lift `β` to the total category of `K`; the lift is
characterized by its evaluations. -/
@[blueprint "strict_lift_of_evaluation"]
theorem exists_strictLiftData :
    ∃ L : StrictLiftData K β, ∃ h : L.pt = pt,
      ∀ {a b : D} (f : a ⟶ b),
        ((ι b).hom ≫ s.map f.op ≫ (ι a).inv) ≫
          eqToHom (congrArg (fun q => (V.ev a).obj (q a)) h.symm) ≫ (V.ev a).map (L.hom f) =
        V.θ f (pt b) ≫ eqToHom (congrArg
          (fun q => (V.ev a).obj ((K.map (β.map f).op).toFunctor.obj (q b))) h.symm) := by
  choose hom hom_spec hom_unique using fun {a b : D} (f : a ⟶ b) => V.exists_hom s pt ι hs f
  refine ⟨{ pt := pt, hom := hom, id_obj := fun a => V.id_obj a (pt a)
            hom_id := ?_, comp_obj := fun f g => V.comp_obj f g (pt _), hom_comp := ?_ }, rfl, ?_⟩
  · intro a
    refine (hom_unique (𝟙 a) _ ?_).symm
    dsimp only
    rw [V.θ_id, eqToHom_map, op_id, s.map_id, Category.id_comp, Iso.hom_inv_id, Category.id_comp]
  · intro a b c f g
    refine (hom_unique (f ≫ g) _ ?_).symm
    dsimp only
    have hf := hom_spec f
    have hg := hom_spec g
    have hn := V.θ_nat f (hom g)
    dsimp only at hf hg hn
    rw [V.θ_comp, ← hg, (V.ev a).map_comp, (V.ev a).map_comp, eqToHom_map, op_comp, s.map_comp]
    simp only [Category.assoc] at hf ⊢
    rw [reassoc_of% hn, ← reassoc_of% hf]
    simp only [Iso.inv_hom_id_assoc]
  · intro a b f
    simpa using hom_spec f

end StrictEvaluation

end HodgeAtoms.Stack
