module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w' w v u

variable {C : Type u} [Category.{v} C]
  {M : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}} {P : Cᵒᵖ ⥤ Type w}

/-- The strong transformation from `M` to the discrete pseudofunctor of the presheaf `P` given
on objects by functions `g` which are constant along morphisms in each fibre and commute with
pullback. -/
@[blueprint "def.stack_layer.strong_trans_to_of_presheaf"]
def strongTransToOfPresheaf
    (g : ∀ a : LocallyDiscrete Cᵒᵖ, M.obj a → P.obj a.as)
    (hmap : ∀ (a : LocallyDiscrete Cᵒᵖ) (x x' : M.obj a), (x ⟶ x') → g a x = g a x')
    (hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : M.obj a),
      g b ((M.map f).toFunctor.obj x) = P.map f.as (g a x)) :
    M.StrongTrans (Pseudofunctor.ofPresheaf.{w'} P) := by
  have hsub : ∀ (a : LocallyDiscrete Cᵒᵖ)
      (A B : (Pseudofunctor.ofPresheaf.{w'} P).obj a), Subsingleton (A ⟶ B) :=
    fun _ _ _ => inferInstance
  refine
    { app := fun a => Functor.toCatHom
        (C := M.obj a) (D := (Pseudofunctor.ofPresheaf.{w'} P).obj a)
        { obj := fun x => ULift.up (Discrete.mk (g a x))
          map := fun {x x'} φ =>
            eqToHom (congrArg (fun y => ULift.up (Discrete.mk y)) (hmap a x x' φ))
          map_id := fun _ => (hsub _ _ _).elim _ _
          map_comp := fun _ _ => (hsub _ _ _).elim _ _ }
      naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (congrArg (fun y => ULift.up (Discrete.mk y)) (hnat f x)))
        (fun _ => (hsub _ _ _).elim _ _))
      naturality_naturality := ?_
      naturality_id := ?_
      naturality_comp := ?_ }
  all_goals
    intros
    ext
    exact (hsub _ _ _).elim _ _

/-- On objects, `strongTransToOfPresheaf` is given by the functions it was built from. -/
theorem strongTransToOfPresheaf_obj
    (g : ∀ a : LocallyDiscrete Cᵒᵖ, M.obj a → P.obj a.as)
    (hmap : ∀ (a : LocallyDiscrete Cᵒᵖ) (x x' : M.obj a), (x ⟶ x') → g a x = g a x')
    (hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : M.obj a),
      g b ((M.map f).toFunctor.obj x) = P.map f.as (g a x))
    (a : LocallyDiscrete Cᵒᵖ) (x : M.obj a) :
    (((strongTransToOfPresheaf.{w'} g hmap hnat).app a).toFunctor.obj x).down.as = g a x := by
  rfl

/-- Two strong transformations into the discrete pseudofunctor of a presheaf which agree on
the underlying sections of all objects are equal. -/
theorem strongTrans_ofPresheaf_ext
    (e₁ e₂ : M.StrongTrans (Pseudofunctor.ofPresheaf.{w'} P))
    (h : ∀ (a : LocallyDiscrete Cᵒᵖ) (x : M.obj a),
      ((e₁.app a).toFunctor.obj x).down.as = ((e₂.app a).toFunctor.obj x).down.as) :
    e₁ = e₂ := by
  have happ : ∀ a, e₁.app a = e₂.app a := by
    intro a
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun _ _ _ => ?_)
    swap
    · exact (IsDiscrete.subsingleton _ _).elim _ _
    exact ULift.ext (Discrete.ext (h a x))
  obtain ⟨app₁, nat₁, _, _, _⟩ := e₁
  obtain ⟨app₂, nat₂, _, _, _⟩ := e₂
  obtain rfl : app₁ = app₂ := funext happ
  obtain rfl : @nat₁ = @nat₂ := by
    funext a b f
    apply Iso.ext
    ext
    exact (IsDiscrete.subsingleton _ _).elim _ _
  rfl

end HodgeAtoms.Stack
