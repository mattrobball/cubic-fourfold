module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

/-- A fibrewise fully faithful morphism of stacks is a representable open
immersion if membership in its essential image is an open condition on tests. -/
theorem representableOpenImmersion_of_open_essential_image {A B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B)
    (full : ∀ V : Scheme.{u}, (f.app ⟨op V⟩).toFunctor.Full)
    (faithful : ∀ V : Scheme.{u}, (f.app ⟨op V⟩).toFunctor.Faithful)
    (image : ∀ (T : Scheme.{u}) (x : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ O : T.Opens, ∀ (V : Scheme.{u}) (g : V ⟶ T),
        (∃ y : A.toSchPseudofunctor.obj ⟨op V⟩, Nonempty
          ((f.app ⟨op V⟩).toFunctor.obj y ≅
            (B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) ↔ Set.range g ⊆ O) :
    representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor f := by
  apply representableOpenImmersion_of_fibres
  intro T t
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T)
  let x := (t.app ⟨op T⟩).toFunctor.obj idT
  obtain ⟨O,hO⟩ := image T x
  refine ⟨O, ?_, ?_⟩
  · intro V z z' eq
    have : (f.app ⟨op V⟩).toFunctor.Full := full V
    have : (f.app ⟨op V⟩).toFunctor.Faithful := faithful V
    have e : z.snd = z'.snd := (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective eq
    let σ := eqToHom e
    let γ := z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map σ ≫ z'.iso.inv
    obtain ⟨φ,hφ⟩ := (f.app ⟨op V⟩).toFunctor.map_surjective γ
    let m : z ⟶ z' :=
      { fst := φ
        snd := σ
        w := by
          change (f.app ⟨op V⟩).toFunctor.map φ ≫ z'.iso.hom =
            z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map σ
          rw [hφ]
          simp [γ] }
    refine ⟨⟨⟨m⟩, ?_⟩⟩
    intro n
    have h : n.snd = m.snd := Subsingleton.elim
      (α := (show ULift.{u+1} (Discrete ((yoneda.obj T).obj (op V))) from z.snd).down ⟶
        (show ULift.{u+1} (Discrete ((yoneda.obj T).obj (op V))) from z'.snd).down) _ _
    apply CategoricalPullback.hom_ext _ h
    apply (f.app ⟨op V⟩).toFunctor.map_injective
    apply (cancel_mono z'.iso.hom).mp
    exact n.w.trans ((congrArg (fun a => z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map a)
      h).trans m.w.symm)
  · intro V g
    rw [← hO V g]
    have e (w : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩)
        (hw : Pseudofunctor.ofPresheaf.objEquiv (op V) w = g) :
        Nonempty ((t.app ⟨op V⟩).toFunctor.obj w ≅
          (B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := by
      refine ⟨eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj ?_) ≪≫
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app idT⟩
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact hw.trans (Category.comp_id g).symm
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨i⟩ := e z.snd hz
      exact ⟨z.fst, ⟨z.iso ≪≫ i⟩⟩
    · rintro ⟨y,⟨i⟩⟩
      let w : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm g
      obtain ⟨j⟩ := e w rfl
      exact ⟨⟨y,w,i ≪≫ j.symm⟩,rfl⟩

end HodgeAtoms.Stack
