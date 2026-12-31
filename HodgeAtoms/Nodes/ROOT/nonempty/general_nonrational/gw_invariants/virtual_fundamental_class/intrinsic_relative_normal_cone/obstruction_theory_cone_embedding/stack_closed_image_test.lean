module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A fibrewise fully faithful map whose essential image on each test object
is cut out by a closed subscheme is a closed immersion. -/
theorem isClosedImmersion_of_closed_image_tests
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hf : ∀ b, (f.app b).toFunctor.Full ∧ (f.app b).toFunctor.Faithful)
    (h : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (Z : Scheme.{u}) (i : Z ⟶ T), AlgebraicGeometry.IsClosedImmersion i ∧
        ∀ (V : Scheme.{u}) (g : V ⟶ T), (f.app ⟨op V⟩).toFunctor.essImage
          ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ↔
          ∃ a : V ⟶ Z, a ≫ i = g) :
    IsClosedImmersion (X := X) (Y := Y) f := by
  classical
  refine ⟨X.isGroupoid, Y.isGroupoid, fun T t => ?_⟩
  let y := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  obtain ⟨Z, i, hi, hZ⟩ := h T y
  have ht (V : Scheme.{u}) (g : V ⟶ T) :
      (f.app ⟨op V⟩).toFunctor.essImage ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩) ↔
        ∃ a : V ⟶ Z, a ≫ i = g := by
    let e : (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y :=
      (t.app ⟨op V⟩).toFunctor.mapIso
        (eqToIso (show (⟨⟨g⟩⟩ : ULift.{u+1} (Discrete (V ⟶ T))) = ⟨⟨g ≫ 𝟙 T⟩⟩ by
          rw [Category.comp_id])) ≪≫
      (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    exact Iff.trans ⟨Functor.essImage.ofIso e, Functor.essImage.ofIso e.symm⟩ (hZ V g)
  let P (b : Scheme.{u}ᵒᵖ) := CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let q (b : Scheme.{u}ᵒᵖ) := CategoricalPullback.π₂ (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  have qF (b : Scheme.{u}ᵒᵖ) : (q b).Full := by
    have := (hf ⟨b⟩).1
    unfold q
    infer_instance
  have qI (b : Scheme.{u}ᵒᵖ) : (q b).Faithful := by
    have := (hf ⟨b⟩).2
    unfold q
    infer_instance
  let obj (b : Scheme.{u}ᵒᵖ) (a : b.unop ⟶ Z) : P b :=
    let w := (ht b.unop (a ≫ i)).2 ⟨a, rfl⟩
    ⟨w.choose, ⟨⟨a ≫ i⟩⟩, Classical.choice w.choose_spec⟩
  let E (b : Scheme.{u}ᵒᵖ) : ULift.{u+1} (Discrete (b.unop ⟶ Z)) ⥤ P b :=
    { obj := fun x => obj b x.down.as
      map := fun {x y} k => eqToHom (congrArg (obj b) (Discrete.eq_of_hom k))
      map_id := fun _ => rfl
      map_comp := fun _ _ => (q b).map_injective Discrete.hom_eq }
  have hE (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
    refine ⟨⟨fun _ => Discrete.hom_eq⟩, ⟨fun {a c} k => ?_⟩, ⟨fun w => ?_⟩⟩
    · have h : a.down.as ≫ i = c.down.as ≫ i := Discrete.eq_of_hom k.snd
      have e : a = c := ULift.ext (Discrete.ext ((cancel_mono i).mp h))
      exact ⟨eqToHom e, (q b).map_injective Discrete.hom_eq⟩
    · obtain ⟨a, ha⟩ := (ht b.unop w.snd.down.as).1 ⟨w.fst, ⟨w.iso⟩⟩
      refine ⟨⟨⟨a⟩⟩, ⟨(q b).preimageIso (eqToIso ?_)⟩⟩
      exact ULift.ext (Discrete.ext ha)
  let R : SpaceRep f t :=
    { space := yoneda.obj Z
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj Z
      equiv := E
      isEquivalence := hE
      naturality := fun {b c} u => NatIso.ofComponents
        (fun x => (q c).preimageIso (eqToIso
          (ULift.ext (Discrete.ext (Category.assoc u.unop x.down.as i)))))
        (fun _ => (q c).map_injective Discrete.hom_eq) }
  refine ⟨R, ?_⟩
  have hbase : R.toBase = yoneda.map i := by ext b x; rfl
  rw [hbase]
  exact MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hi

end HodgeAtoms.Stack
