module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The total category of the slice pseudofunctor of a stack over a scheme

For a stack `X` over a scheme `S`, the total category of the slice pseudofunctor of `X` is
equivalent to the total category of `X`, and the comparison is compatible with the forgetful
functors to `Over S`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a stack over a scheme `S` and let `hz` be a terminality proof for the identity
point of the scheme stack of `S`. Then the forgetful functor `R` from the total category of the
slice pseudofunctor of `X` to the total category of `X` is an equivalence, and the composite of
`R` with the total functor of the structure morphism of `X` and the slice functor at the
terminal point is naturally isomorphic to the projection of the slice pseudofunctor to `Over S`. -/
theorem StackOver.exists_sliceProperty_total_equivalence
    {S : Scheme.{u}} (X : StackOver S)
    (hz : IsTerminal (⟨S, ⟨⟨𝟙 S⟩⟩⟩ :
      (schemeStack S).toSchPseudofunctor.CoGrothendieck)) :
    let z : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
    let D : (schemeStack S).toSchPseudofunctor.CoGrothendieck ⥤ Over S :=
      (Over.equivalenceOfIsTerminal hz).inverse ⋙
        Over.post (X := z)
          (Pseudofunctor.CoGrothendieck.forget (schemeStack S).toSchPseudofunctor)
    ∃ R : X.sliceProperty.fullsubcategory.CoGrothendieck ⥤
        X.X.toSchPseudofunctor.CoGrothendieck,
      R.IsEquivalence ∧
        Nonempty (R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase ⋙ D ≅
          Pseudofunctor.CoGrothendieck.forget X.sliceProperty.fullsubcategory) := by
  let Y : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1} :=
    (schemeStack S).toSchPseudofunctor
  let z : Y.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
  let D : Y.CoGrothendieck ⥤ Over S :=
    (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget Y)
  let QW := X.sliceProperty.fullsubcategory
  let R := StackOver.slicePropertyTotal X
  refine ⟨R, StackOver.slicePropertyTotal_isEquivalence X, ?_⟩
  change Nonempty (R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase ⋙ D ≅
    Pseudofunctor.CoGrothendieck.forget QW)
  have hzbase : ∀ x : Y.CoGrothendieck, (hz.from x).base = x.fiber.down.as := fun x =>
    (Category.comp_id _).symm.trans (hz.from x).fiber.eq.symm
  let isoComp : ∀ A : QW.CoGrothendieck,
      (R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase ⋙ D).obj A ≅
        (Pseudofunctor.CoGrothendieck.forget QW).obj A := fun A => by
    let x := A.fiber.obj
    have hx : (X.toBase.app ⟨op A.base.left⟩).toFunctor.obj x =
        (⟨⟨A.base.hom⟩⟩ : Y.obj ⟨op A.base.left⟩) :=
      (StackOver.sliceProperty_iff X A.base x).1 A.fiber.property
    have hRA : R.obj A = (⟨A.base.left, x⟩ : X.X.toSchPseudofunctor.CoGrothendieck) :=
      StackOver.slicePropertyTotal_obj X A
    let bA0 : Y.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map X.toBase).obj (R.obj A)
    let bA : Y.CoGrothendieck :=
      ⟨A.base.left, (X.toBase.app ⟨op A.base.left⟩).toFunctor.obj x⟩
    have hM : bA0 = bA := by
      change (Pseudofunctor.CoGrothendieck.map X.toBase).obj (R.obj A) = bA
      rw [hRA]
      rfl
    have hbase : (hz.from bA).base = A.base.hom := by
      have h1 : (hz.from bA).base = bA.fiber.down.as := hzbase bA
      have h2 : bA.fiber.down.as = A.base.hom :=
        congrArg (fun y : Y.obj ⟨op A.base.left⟩ => y.down.as) hx
      exact h1.trans h2
    have hA : (R.obj A).base = A.base.left :=
      congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base) hRA
    have htri : (eqToIso hA).hom ≫ A.base.hom =
        ((R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase ⋙ D).obj A).hom := by
      change eqToHom hA ≫ A.base.hom = (hz.from bA0).base
      have hbase0 : (hz.from bA0).base =
          (eqToHom hM).base ≫ (hz.from bA).base := by
        exact (congrArg (fun k : bA0 ⟶ z => k.base)
          (hz.comp_from (X := bA0) (Y := bA) (eqToHom hM))).symm
      have hbaseEq : (eqToHom hM).base = eqToHom hA := by
        have hbeam : ∀ {U V : Y.CoGrothendieck} (h : U = V),
            (eqToHom h).base =
              eqToHom (congrArg (fun C : Y.CoGrothendieck => C.base) h) := by
          intro U V h
          cases h
          rfl
        rw [hbeam hM]
        have hpr : congrArg (fun C : Y.CoGrothendieck => C.base) hM = hA :=
          Subsingleton.elim _ _
        rw [hpr]
        rfl
      rw [hbase0, hbaseEq, hbase]
      rfl
    exact Over.isoMk (eqToIso hA) htri
  have hiso_comp_left : ∀ A : QW.CoGrothendieck,
      (isoComp A).hom.left =
        eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
          (StackOver.slicePropertyTotal_obj X A)) := fun A => by
    dsimp [isoComp]
    rfl
  refine ⟨NatIso.ofComponents isoComp ?_⟩
  intro A B f
  apply Over.OverMorphism.ext
  have hL : ((R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase ⋙ D).map f).left =
      (R.map f).base := by
    rfl
  rw [Over.comp_left, Over.comp_left, hiso_comp_left A, hiso_comp_left B, hL,
    StackOver.slicePropertyTotal_map_base X f]
  have hp : Over.Hom.left ((Pseudofunctor.CoGrothendieck.forget QW).map f) =
      f.base.left := rfl
  rw [hp]
  have hcancel :
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X B)).symm ≫
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X B)) = 𝟙 B.base.left := by
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  calc
    (eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X A)) ≫
      f.base.left ≫
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X B)).symm) ≫
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X B))
        = eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
            (StackOver.slicePropertyTotal_obj X A)) ≫
          f.base.left ≫
          (eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
            (StackOver.slicePropertyTotal_obj X B)).symm ≫
            eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
              (StackOver.slicePropertyTotal_obj X B))) := by
          rw [Category.assoc, Category.assoc]
    _ = eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
            (StackOver.slicePropertyTotal_obj X A)) ≫ f.base.left := by
          rw [hcancel, Category.comp_id]

end HodgeAtoms.Stack

