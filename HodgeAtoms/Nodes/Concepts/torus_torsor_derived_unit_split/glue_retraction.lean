module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Whiskering

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v

/-- A natural family of linear retractions on a cover-dense locally full
family of test objects gives a retraction of sheaves of modules. -/
theorem splitMono_of_coverDense_module_retraction
    {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology D}
    (G : C ⥤ D) [G.IsCoverDense J] [G.IsLocallyFull J]
    [J.HasSheafCompose (forget AddCommGrpCat.{v})]
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{v} R} (ε : N ⟶ M)
    (r : ∀ X : C, M.val.obj (op (G.obj X)) ⟶ N.val.obj (op (G.obj X)))
    (hr : ∀ (X : C) (x : N.val.obj (op (G.obj X))),
      r X (ε.val.app (op (G.obj X)) x) = x)
    (hn : ∀ {X Y : C} (f : X ⟶ Y) (x : M.val.obj (op (G.obj Y))),
      r X (M.val.map (G.map f).op x) = N.val.map (G.map f).op (r Y x)) :
    Nonempty (SplitMono ε) := by
  let U := SheafOfModules.toSheaf R ⋙ sheafCompose J (forget AddCommGrpCat.{v})
  let α : G.op ⋙ (U.obj M).obj ⟶ G.op ⋙ (U.obj N).obj :=
    { app := fun X => TypeCat.ofHom (fun x => r X.unop x)
      naturality := fun X Y f => by
        ext x
        exact hn f.unop x }
  let β := Functor.IsCoverDense.Types.presheafHom
    (G := G) (ℱ := (U.obj M).obj) (ℱ' := U.obj N) α
  let b (X : Dᵒᵖ) (x : M.val.obj X) : N.val.obj X := β.app X x
  have hb (X : Dᵒᵖ) {Y : C} (f : G.obj Y ⟶ X.unop) (x : M.val.obj X) :
      N.val.map f.op (b X x) = r Y (M.val.map f.op x) :=
    Functor.IsCoverDense.Types.appHom_restrict
      (G := G) (ℱ := (U.obj M).obj) (ℱ' := U.obj N) α f.op x
  have sep (X : Dᵒᵖ) {s t : N.val.obj X}
      (h : ∀ ⦃Y : C⦄ (f : G.obj Y ⟶ X.unop), N.val.map f.op s = N.val.map f.op t) :
      s = t := Functor.IsCoverDense.ext G (U.obj N) X.unop h
  let l (X : Dᵒᵖ) : M.val.obj X ⟶ N.val.obj X := ModuleCat.ofHom
    { toFun := b X
      map_add' := fun x y => by
        apply sep X
        intro Y f
        rw [hb, map_add, map_add, hb, hb]
        exact map_add (r Y).hom _ _
      map_smul' := fun a x => by
        change b X (a • x) = a • b X x
        apply sep X
        intro Y f
        rw [hb, M.val.map_smul, N.val.map_smul, hb]
        exact map_smul (r Y).hom _ _ }
  let ρ : M ⟶ N := ⟨{
    app := l
    naturality := fun f => by
      ext x
      exact β.naturality_apply f x }⟩
  refine ⟨⟨ρ, ?_⟩⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  ext x
  change b X (ε.val.app X x) = x
  apply sep X
  intro Y f
  rw [hb, ← PresheafOfModules.naturality_apply]
  exact hr Y _

end HodgeAtoms.Stack
