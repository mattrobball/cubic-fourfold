module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Scheme

public section

universe u w

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Let framed objects over `P` be universal. If the frame scheme `E` of an object `ξ` over `S`
carries the universal property of frames, then every point of `P` whose universal object maps to
`ξ` is the image under `ε` of a section of `E`. -/
@[blueprint "HodgeAtoms.Stack.frameSection_exists"]
theorem frameSection_exists {S0 : Scheme.{u}} {P S E : Over S0}
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Fr : ∀ T : Over S0, F.obj ⟨op T⟩ → Type w)
    (push : ∀ (T : Over S0) (X Y : F.obj ⟨op T⟩), (X ⟶ Y) → Fr T X → Fr T Y)
    (pull : ∀ (T' T : Over S0) (a : T' ⟶ T) (X : F.obj ⟨op T⟩), Fr T X →
      Fr T' ((F.map a.op.toLoc).toFunctor.obj X))
    (push_id : ∀ T X (φ : Fr T X), push T X X (𝟙 X) φ = φ)
    (push_comp : ∀ T X Y Z (f : X ⟶ Y) (g : Y ⟶ Z) (φ : Fr T X),
      push T X Z (f ≫ g) φ = push T Y Z g (push T X Y f φ))
    (pull_push : ∀ T' T (a : T' ⟶ T) X Y (f : X ⟶ Y) (φ : Fr T X),
      pull T' T a Y (push T X Y f φ) =
        push T' _ _ ((F.map a.op.toLoc).toFunctor.map f) (pull T' T a X φ))
    (pull_comp : ∀ T'' T' T (a : T' ⟶ T) (b : T'' ⟶ T') X (φ : Fr T X),
      pull T'' T (b ≫ a) X φ =
        push T'' _ _ ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)
          (pull T'' T' b _ (pull T' T a X φ)))
    (u : F.obj ⟨op P⟩) (φu : Fr P u)
    (huniv : ∀ T X (φ : Fr T X), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ X, push T _ _ f (pull T P p u φu) = φ)
    (ξ : F.obj ⟨op S⟩) (π : E ⟶ S) (ε : E ⟶ P)
    (τ : Fr E ((F.map π.op.toLoc).toFunctor.obj ξ))
    (h1 : ∀ φ : Fr S ((F.map (𝟙 S : S ⟶ S).op.toLoc).toFunctor.obj ξ),
      ∃ l : S ⟶ E, ∃ h : l ≫ π = 𝟙 S,
        push S _ _ ((F.mapComp' π.op.toLoc l.op.toLoc (𝟙 S : S ⟶ S).op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app ξ) (pull S _ l _ τ) = φ)
    (h3 : ∃ α : (F.map ε.op.toLoc).toFunctor.obj u ⟶ (F.map π.op.toLoc).toFunctor.obj ξ,
      push E _ _ α (pull E P ε u φu) = τ)
    (p : S ⟶ P) (f : (F.map p.op.toLoc).toFunctor.obj u ⟶ ξ) :
    ∃ l : S ⟶ E, l ≫ π = 𝟙 S ∧ l ≫ ε = p := by
  let Rep : ∀ (T : Over S0) (X : F.obj ⟨op T⟩), (T ⟶ P) → Fr T X → Prop := fun T X p' ψ =>
    ∃ f : (F.map p'.op.toLoc).toFunctor.obj u ⟶ X, push T _ _ f (pull T P p' u φu) = ψ
  have Rep_push : ∀ (T : Over S0) (X X' : F.obj ⟨op T⟩) (p' : T ⟶ P) (ψ : Fr T X) (g : X ⟶ X'),
      Rep T X p' ψ → Rep T X' p' (push T X X' g ψ) := by
    rintro T X X' p' ψ g ⟨f, rfl⟩
    exact ⟨f ≫ g, push_comp _ _ _ _ _ _ _⟩
  have Rep_pull : ∀ (T' T : Over S0) (b : T' ⟶ T) (X : F.obj ⟨op T⟩) (p' : T ⟶ P) (ψ : Fr T X),
      Rep T X p' ψ → Rep T' _ (b ≫ p') (pull T' T b X ψ) := by
    rintro T' T b X p' ψ ⟨f, rfl⟩
    have h1 := pull_comp T' T P p' b u φu
    have h2 : pull T' T b _ (pull T P p' u φu) =
        push T' _ _ ((F.mapComp p'.op.toLoc b.op.toLoc).hom.toNatTrans.app u)
          (pull T' P (b ≫ p') u φu) := by
      have hid : (F.mapComp p'.op.toLoc b.op.toLoc).inv.toNatTrans.app u ≫
          (F.mapComp p'.op.toLoc b.op.toLoc).hom.toNatTrans.app u = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      refine Eq.symm ((congrArg (push T' _ _
        ((F.mapComp p'.op.toLoc b.op.toLoc).hom.toNatTrans.app u)) h1).trans ?_)
      refine (push_comp _ _ _ _ _ _ _).symm.trans ?_
      rw [hid]
      exact push_id _ _ _
    refine ⟨(F.mapComp p'.op.toLoc b.op.toLoc).hom.toNatTrans.app u ≫
      (F.map b.op.toLoc).toFunctor.map f, ?_⟩
    exact (push_comp _ _ _ _ _ _ _).trans ((congrArg (push T' _ _ ((F.map b.op.toLoc).toFunctor.map f))
      h2.symm).trans (pull_push T' T b _ _ f _).symm)
  have hφ : Rep S ξ p (push S _ _ f (pull S P p u φu)) := ⟨f, rfl⟩
  have hφ1 := Rep_pull S S (𝟙 S) ξ p _ hφ
  obtain ⟨l, hl, htr⟩ := h1 (pull S S (𝟙 S) ξ (push S _ _ f (pull S P p u φu)))
  refine ⟨l, hl, ?_⟩
  obtain ⟨α, hα⟩ := h3
  have hτ : Rep _ _ ε τ := ⟨α, hα⟩
  have h5 := Rep_push S _ _ _ _ ((F.mapComp' π.op.toLoc l.op.toLoc (𝟙 S : S ⟶ S).op.toLoc
    (by rw [← hl]; rfl)).inv.toNatTrans.app ξ) (Rep_pull S _ l _ _ _ hτ)
  rw [htr] at h5
  have huq := huniv S _ (pull S S (𝟙 S) ξ (push S _ _ f (pull S P p u φu)))
  exact (huq.unique h5 hφ1).trans (Category.id_comp p)

end HodgeAtoms.Stack
