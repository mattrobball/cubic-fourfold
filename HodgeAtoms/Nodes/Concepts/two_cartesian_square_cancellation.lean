module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

/-!
# Cancellation of 2-Cartesian squares of stacks over the stack of a scheme
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

section Cancel

open CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {X : Type u₃} [Category.{v₃} X] {Y : Type u₄} [Category.{v₄} Y]
  {D : Type u₅} [Category.{v₅} D] {S : Type u₆} [Category.{v₆} S]

/-- Cancellation for categorical pullback squares over a base with at most one morphism between
two objects: if the right-hand square and the outer rectangle are categorical pullbacks, then so
is the left-hand square, with any given commutation isomorphism. -/
private theorem isEquivalence_left_of_outer
    (k : A ⥤ X) (p : A ⥤ B) (f : X ⥤ Y) (s : B ⥤ Y) (q : B ⥤ D) (t : Y ⥤ S) (d : D ⥤ S)
    (hS : ∀ {x y : S} (a b : x ⟶ y), a = b)
    (cB : s ⋙ t ≅ q ⋙ d) (cA : k ⋙ (f ⋙ t) ≅ (p ⋙ q) ⋙ d) (c : k ⋙ f ≅ p ⋙ s)
    (hB : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback t d B).obj
      { fst := s, snd := q, iso := cB }).IsEquivalence)
    (hA : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback (f ⋙ t) d A).obj
      { fst := k, snd := p ⋙ q, iso := cA }).IsEquivalence) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f s A).obj
      { fst := k, snd := p, iso := c }).IsEquivalence := by
  let FB := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback t d B).obj
    { fst := s, snd := q, iso := cB }
  let FA := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback (f ⋙ t) d A).obj
    { fst := k, snd := p ⋙ q, iso := cA }
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f s A).obj
    { fst := k, snd := p, iso := c }
  have : FB.IsEquivalence := hB
  have : FA.IsEquivalence := hA
  have hBext : ∀ {x y : B} (g h : x ⟶ y), s.map g = s.map h → q.map g = q.map h → g = h :=
    fun g h h₁ h₂ => FB.map_injective (CategoricalPullback.hom_ext h₁ h₂)
  have hfaith : F.Faithful :=
    { map_injective := fun {a a'} g h e => FA.map_injective (CategoricalPullback.hom_ext
        (congrArg (fun w : F.obj a ⟶ F.obj a' => w.fst) e)
        (congrArg (fun w : F.obj a ⟶ F.obj a' => q.map w.snd) e)) }
  have hfull : F.Full :=
    { map_surjective := fun {a a'} φ => by
        obtain ⟨g, hg⟩ := FA.map_surjective
          (show FA.obj a ⟶ FA.obj a' from ⟨φ.fst, q.map φ.snd, hS _ _⟩)
        have h₁ : k.map g = φ.fst := congrArg CategoricalPullback.Hom.fst hg
        have h₂ : q.map (p.map g) = q.map φ.snd := congrArg CategoricalPullback.Hom.snd hg
        refine ⟨g, CategoricalPullback.hom_ext h₁ (hBext _ _ ?_ h₂)⟩
        have hw : f.map φ.fst ≫ c.hom.app a' = c.hom.app a ≫ s.map φ.snd := φ.w
        have hn : f.map (k.map g) ≫ c.hom.app a' = c.hom.app a ≫ s.map (p.map g) :=
          c.hom.naturality g
        rw [← cancel_epi (c.hom.app a)]
        exact hn.symm.trans ((congrArg (fun w => f.map w ≫ c.hom.app a') h₁).trans hw) }
  have hess : F.EssSurj :=
    { mem_essImage := fun y => by
        let z : CategoricalPullback (f ⋙ t) d :=
          ⟨y.fst, q.obj y.snd, t.mapIso y.iso ≪≫ cB.app y.snd⟩
        let a := FA.objPreimage z
        let e : FA.obj a ≅ z := FA.objObjPreimageIso z
        let e₁ : k.obj a ≅ y.fst := (CategoricalPullback.π₁ (f ⋙ t) d).mapIso e
        let e₂ : q.obj (p.obj a) ≅ q.obj y.snd := (CategoricalPullback.π₂ (f ⋙ t) d).mapIso e
        let e₃ : s.obj (p.obj a) ≅ s.obj y.snd := (c.app a).symm ≪≫ f.mapIso e₁ ≪≫ y.iso
        let ε : FB.obj (p.obj a) ≅ FB.obj y.snd := CategoricalPullback.mkIso e₃ e₂ (hS _ _)
        let β : p.obj a ≅ y.snd := FB.preimageIso ε
        have hβ : s.map β.hom = e₃.hom :=
          congrArg CategoricalPullback.Hom.fst (FB.map_preimage ε.hom)
        refine ⟨a, ⟨CategoricalPullback.mkIso e₁ β ?_⟩⟩
        change f.map e₁.hom ≫ y.iso.hom = c.hom.app a ≫ s.map β.hom
        rw [hβ]
        exact (Iso.hom_inv_id_app_assoc c a _).symm }
  exact { faithful := hfaith, full := hfull, essSurj := hess }

end Cancel

/-- A 2-Cartesian square of stacks has a commutation cell for which every fibrewise comparison
with the categorical pullback is an equivalence. -/
private theorem exists_cell_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    ∃ c : (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from top) ≫
        (show B.toSchPseudofunctor ⟶ D.toSchPseudofunctor from right) ≅
        (show A.toSchPseudofunctor ⟶ C.toSchPseudofunctor from left) ≫
        (show C.toSchPseudofunctor ⟶ D.toSchPseudofunctor from bottom),
      ∀ b : Scheme.{u}ᵒᵖ,
        ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (right.app ⟨b⟩).toFunctor (bottom.app ⟨b⟩).toFunctor
          (A.toSchPseudofunctor.obj ⟨b⟩)).obj
          { fst := (top.app ⟨b⟩).toFunctor
            snd := (left.app ⟨b⟩).toFunctor
            iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨b⟩) }).IsEquivalence := by
  obtain ⟨sq, h₁, h₂, h₃⟩ := h
  obtain ⟨g₁, g₂, g₃, apex, fst, snd, comm, he⟩ := sq
  dsimp only at h₁ h₂ h₃
  subst h₁
  cases eq_of_heq h₂
  cases eq_of_heq h₃
  exact ⟨comm, he⟩

/-- Cancellation for 2-Cartesian squares of stacks over the stack of a scheme. If the right-hand
square and the outer rectangle are 2-Cartesian, so is the left-hand square, for every
prescribed commutation cell. -/
@[blueprint "two_cartesian_square_cancellation"]
theorem exists_squareAt_of_outer {S : Scheme.{u}} {A B X Y D : StackInGroupoids.{u}}
    (k : A.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (s : B.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (q : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (t : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (d : D.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (hB : IsTwoCartesian (A := B) (B := Y) (C := D) (D := schemeStack S) s q t d)
    (q' : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor) (hq : p ≫ q = q')
    (t' : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (ht : f ≫ t = t')
    (hA : IsTwoCartesian (A := A) (B := X) (C := D) (D := schemeStack S) k q' t' d)
    (c : k ≫ f ≅ p ≫ s) :
    ∃ sq : TwoCartesianSquareAt f s k p, cartesianSquareCell sq = c := by
  subst hq ht
  obtain ⟨cB, hB⟩ := exists_cell_of_isTwoCartesian hB
  obtain ⟨cA, hA⟩ := exists_cell_of_isTwoCartesian hA
  let Q : TwoCartesianSquare f s :=
    { isGroupoidValued_source := X.isGroupoid
      isGroupoidValued_target := Y.isGroupoid
      isGroupoidValued_base := B.isGroupoid
      apex := A.toSchPseudofunctor
      fst := k
      snd := p
      comm := c
      isEquivalence := fun b => isEquivalence_left_of_outer
        (k.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor
        (s.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        (d.app ⟨b⟩).toFunctor
        (fun {x y} g h => @hom_schemeFibre_eq S b x y g h)
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cB ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA ⟨b⟩))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨b⟩)) (hB b) (hA b) }
  exact ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl,
    (cartesianSquareCell_eq_comm _).trans
      (TwoCartesianSquareAt.comm_mk_self Q rfl HEq.rfl HEq.rfl)⟩

end HodgeAtoms
