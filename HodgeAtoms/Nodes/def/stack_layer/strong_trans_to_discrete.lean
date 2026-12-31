module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w l v u

variable {K : Type u} [Category.{v} K]
  {M : Pseudofunctor (LocallyDiscrete K) Cat.{w, max w l}} {P : K ⥤ Type w}

/-- A strong transformation from `M` to the discrete pseudofunctor of `P` is uniquely
determined by object values `v` which are constant along morphisms in each fibre and
commute with the maps of `P`. -/
theorem existsUnique_strongTrans_discrete
    (v : ∀ k : LocallyDiscrete K, M.obj k → P.obj k.as)
    (hmap : ∀ (k : LocallyDiscrete K) (x x' : M.obj k), (x ⟶ x') → v k x = v k x')
    (hnat : ∀ {a b : LocallyDiscrete K} (f : a ⟶ b) (x : M.obj a),
      v b ((M.map f).toFunctor.obj x) = P.map f.as (v a x)) :
    ∃! ev : M.StrongTrans (P ⋙ discreteCat.{w, l}).toPseudofunctor',
      ∀ (k : LocallyDiscrete K) (x : M.obj k),
        ((ev.app k).toFunctor.obj x).down.as = v k x := by
  have hsub : ∀ (a : LocallyDiscrete K)
      (A B : ((P ⋙ discreteCat.{w, l}).toPseudofunctor').obj a), Subsingleton (A ⟶ B) := by
    intro a A B
    exact ⟨fun φ ψ => Discrete.hom_eq⟩
  have hext : ∀ (e₁ e₂ : M.StrongTrans (P ⋙ discreteCat.{w, l}).toPseudofunctor'),
      (∀ (a : LocallyDiscrete K) (x : M.obj a),
        ((e₁.app a).toFunctor.obj x).down.as = ((e₂.app a).toFunctor.obj x).down.as) →
      e₁ = e₂ := by
    intro e₁ e₂ h
    have happ : ∀ a, e₁.app a = e₂.app a := by
      intro a
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun x => ?_) (fun _ _ _ => ?_)
      swap
      · exact (hsub _ _ _).elim _ _
      exact ULift.ext (Discrete.ext (h a x))
    obtain ⟨app₁, nat₁, _, _, _⟩ := e₁
    obtain ⟨app₂, nat₂, _, _, _⟩ := e₂
    obtain rfl : app₁ = app₂ := funext happ
    obtain rfl : @nat₁ = @nat₂ := by
      funext a b f
      apply Iso.ext
      ext
      exact (hsub _ _ _).elim _ _
    rfl
  refine ⟨{ app := fun a => Functor.toCatHom
              (C := M.obj a) (D := ((P ⋙ discreteCat.{w, l}).toPseudofunctor').obj a)
              { obj := fun x => ULift.up (Discrete.mk (v a x))
                map := fun {x x'} φ =>
                  eqToHom (congrArg (fun y => ULift.up (Discrete.mk y)) (hmap a x x' φ))
                map_id := fun _ => (hsub _ _ _).elim _ _
                map_comp := fun _ _ => (hsub _ _ _).elim _ _ }
            naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
              (fun x => eqToIso (congrArg (fun y => ULift.up (Discrete.mk y)) (hnat f x)))
              (fun _ => (hsub _ _ _).elim _ _))
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, ?_, ?_⟩
  · intros
    ext
    exact (hsub _ _ _).elim _ _
  · intros
    ext
    exact (hsub _ _ _).elim _ _
  · intros
    ext
    exact (hsub _ _ _).elim _ _
  · intro k x
    rfl
  · intro e' he'
    apply hext
    intro k x
    rw [he' k x]
    rfl

end HodgeAtoms.Stack
