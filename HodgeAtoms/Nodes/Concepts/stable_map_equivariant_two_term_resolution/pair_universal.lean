module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory
namespace HodgeAtoms
universe u w

/-- Frames on the objects of a category fibred in groupoids, with functorial transport in each fibre and compatible pullbacks along maps of test schemes. -/
structure FrameTransportSystem {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1}) where
  Fr : ∀ T : Over S, F.obj ⟨op T⟩ → Type w
  push : ∀ {T : Over S} {X Y : F.obj ⟨op T⟩}, (X ⟶ Y) → Fr T X → Fr T Y
  pull : ∀ {T' T : Over S} (a : T' ⟶ T) {X : F.obj ⟨op T⟩}, Fr T X →
    Fr T' ((F.map a.op.toLoc).toFunctor.obj X)
  push_id : ∀ {T X} (φ : Fr T X), push (𝟙 X) φ = φ
  push_comp : ∀ {T} {X Y Z : F.obj ⟨op T⟩} (f : X ⟶ Y) (g : Y ⟶ Z) (φ : Fr T X),
    push (f ≫ g) φ = push g (push f φ)
  pull_push : ∀ {T' T} (a : T' ⟶ T) {X Y} (f : X ⟶ Y) (φ : Fr T X),
    pull a (push f φ) = push ((F.map a.op.toLoc).toFunctor.map f) (pull a φ)
  pull_comp : ∀ {T'' T' T} (a : T' ⟶ T) (b : T'' ⟶ T') {X} (φ : Fr T X),
    pull (b ≫ a) φ = push ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)
      (pull b (pull a φ))

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1}}
    (A B : FrameTransportSystem.{u,w} F) {P U : Over S} (b : U ⟶ P)
    {x : F.obj ⟨op P⟩} (φ : A.Fr P x) (ψ : B.Fr U ((F.map b.op.toLoc).toFunctor.obj x))

/-- Rigidity of the first universal frame persists after adjoining a second frame over its representing scheme. -/
theorem framePairRigid
    (rigid : ∀ T Y (p : T ⟶ P) (f g : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (T : Over S) (Y : F.obj ⟨op T⟩) (l : T ⟶ U)
    (f g : (F.map l.op.toLoc).toFunctor.obj ((F.map b.op.toLoc).toFunctor.obj x) ⟶ Y)
    (h : (A.push f (A.pull l (A.pull b φ)), B.push f (B.pull l ψ)) =
      (A.push g (A.pull l (A.pull b φ)), B.push g (B.pull l ψ))) : f = g := by
  let e := (Cat.Hom.toNatIso (F.mapComp b.op.toLoc l.op.toLoc)).app x
  apply (cancel_epi e.hom).mp
  apply rigid T Y (l ≫ b)
  erw [A.pull_comp, A.push_comp, A.push_comp]
  change A.push f (A.push e.hom (A.push e.inv _)) =
    A.push g (A.push e.hom (A.push e.inv _))
  erw [← A.push_comp e.inv e.hom, e.inv_hom_id, A.push_id]
  exact congrArg Prod.fst h

/-- If the first frame rigidly represents framed objects and the second frame is represented over the first universal object, their ordered pair represents doubly framed objects. -/
theorem framePairUniversal (hG : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩))
    (first : ∀ T Y (α : A.Fr T Y), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y, A.push f (A.pull p φ) = α)
    (rigid : ∀ T Y (p : T ⟶ P) (f g : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (second : ∀ T (p : T ⟶ P) (β : B.Fr T ((F.map p.op.toLoc).toFunctor.obj x)),
      ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
        B.push ((F.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst h; rfl)).inv.toNatTrans.app x)
          (B.pull l ψ) = β)
    (T : Over S) (Y : F.obj ⟨op T⟩) (z : A.Fr T Y × B.Fr T Y) :
    ∃! l : T ⟶ U, ∃ g : (F.map l.op.toLoc).toFunctor.obj ((F.map b.op.toLoc).toFunctor.obj x) ⟶ Y,
      (A.push g (A.pull l (A.pull b φ)), B.push g (B.pull l ψ)) = z := by
  have := hG T
  obtain ⟨p, ⟨f, hf⟩, hp⟩ := first T Y z.1
  obtain ⟨l, ⟨hl, he⟩, hu⟩ := second T p (B.push (inv f) z.2)
  have read (k : T ⟶ U) (hk : k ≫ b = p) :
      A.push (((F.mapComp' b.op.toLoc k.op.toLoc p.op.toLoc
        (by subst hk; rfl)).inv.toNatTrans.app x) ≫ f) (A.pull k (A.pull b φ)) = z.1 := by
    subst hk
    have key : F.mapComp' b.op.toLoc k.op.toLoc (k ≫ b).op.toLoc rfl = F.mapComp b.op.toLoc k.op.toLoc := F.mapComp'_eq_mapComp _ _
    erw [key, A.push_comp, ← A.pull_comp, hf]
  refine ⟨l, ⟨_, Prod.ext (read l hl) ?_⟩, ?_⟩
  · change B.push (_ ≫ f) (B.pull l ψ) = z.2
    rw [B.push_comp, he, ← B.push_comp, IsIso.inv_hom_id, B.push_id]
  · rintro k ⟨g, hg⟩
    let e := (Cat.Hom.toNatIso (F.mapComp b.op.toLoc k.op.toLoc)).app x
    have hk : k ≫ b = p := by
      apply hp
      refine ⟨e.hom ≫ g, ?_⟩
      erw [A.pull_comp, A.push_comp]
      change A.push g (A.push e.hom (A.push e.inv _)) = z.1
      erw [← A.push_comp e.inv e.hom, e.inv_hom_id, A.push_id]
      exact congrArg Prod.fst hg
    apply hu
    refine ⟨hk, ?_⟩
    let a := (F.mapComp' b.op.toLoc k.op.toLoc p.op.toLoc (by subst hk; rfl)).inv.toNatTrans.app x
    have h₁ : A.push g (A.pull k (A.pull b φ)) = z.1 := congrArg Prod.fst hg
    have h₂ : B.push g (B.pull k ψ) = z.2 := congrArg Prod.snd hg
    have hgf : g = a ≫ f := by
      apply (cancel_epi e.hom).mp
      apply rigid T Y (k ≫ b)
      erw [A.pull_comp, A.push_comp e.hom, A.push_comp e.hom]
      change A.push g (A.push e.hom (A.push e.inv _)) =
        A.push (a ≫ f) (A.push e.hom (A.push e.inv _))
      erw [← A.push_comp e.inv e.hom, e.inv_hom_id, A.push_id]
      exact h₁.trans (read k hk).symm
    change B.push a (B.pull k ψ) = _
    rw [← h₂, hgf, B.push_comp, ← B.push_comp f, IsIso.hom_inv_id, B.push_id]

end HodgeAtoms
