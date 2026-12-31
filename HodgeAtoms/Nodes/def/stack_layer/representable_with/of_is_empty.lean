module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- A morphism from the stack of an empty scheme to a stack in groupoids is representable with
smooth projections. -/
@[blueprint "is_representable_with_smooth_of_is_empty"]
theorem isRepresentableWith_smooth_of_isEmpty (X : Scheme.{u}) [IsEmpty X]
    (G : SchPseudofunctor.{u}) [G.IsStack Scheme.fppfTopology] (hG : IsGroupoidValued G)
    (q : (schemeStack X).toSchPseudofunctor.StrongTrans G) :
    IsRepresentableWith (HoldsViaSome @Smooth) q := by
  rw [isRepresentableWith_iff]
  refine ⟨fun b => (schemeStack X).isGroupoid b, hG, fun T t => ?_⟩
  have hmaps : ∀ {b Y : Scheme.{u}} (_ : b ⟶ X) (g g' : b ⟶ Y), g = g' := by
    intro b Y k g g'
    have : IsEmpty b := Function.isEmpty k
    exact (isInitialOfIsEmpty (X := b)).hom_ext g g'
  have hfib : ∀ {b : Scheme.{u}} (_ : b ⟶ X) (x y : G.obj ⟨op b⟩),
      Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
    intro b k x y
    have h := empty_fiber_iso_and_subsingleton ⟨G, fun T => hG T, inferInstance⟩
      (Function.isEmpty k) x y
    exact ⟨h.1.map Iso.hom, h.2⟩
  have hsX : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack X).toSchPseudofunctor.obj ⟨b⟩),
      Subsingleton (x ⟶ y) := fun b x y =>
    inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  have hsT : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      Subsingleton (x ⟶ y) := fun b x y =>
    inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  have hsP : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (x ⟶ y) := by
    intro b x y
    refine ⟨fun a c => CategoricalPullback.hom_ext ?_ ?_⟩
    · have := hsX b x.fst y.fst
      exact Subsingleton.elim _ _
    · have := hsT b x.snd y.snd
      exact Subsingleton.elim _ _
  -- Every object of the fibre product over `b` is isomorphic to any other one.
  have hiso : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Nonempty (x ≅ y) := by
    intro b x y
    let k : b.unop ⟶ X := x.fst.down.as
    have h1 : x.fst = y.fst := ULift.down_injective (Discrete.ext (hmaps k _ _))
    have h2 : x.snd = y.snd := ULift.down_injective (Discrete.ext (hmaps k _ _))
    exact ⟨CategoricalPullback.mkIso (eqToIso h1) (eqToIso h2)
      ((hfib k _ _).2.elim _ _)⟩
  have hobj : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ (∅ : Scheme.{u})),
      Nonempty (CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := by
    intro b k
    have : IsEmpty b.unop := Function.isEmpty k
    let kX : b.unop ⟶ X := (isInitialOfIsEmpty (X := b.unop)).to X
    let kT : b.unop ⟶ T := (isInitialOfIsEmpty (X := b.unop)).to T
    let a : (schemeStack X).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨kX⟩⟩
    let c : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨kT⟩⟩
    obtain ⟨e⟩ := (hfib kX ((q.app ⟨b⟩).toFunctor.obj a) ((t.app ⟨b⟩).toFunctor.obj c)).1
    have : IsGroupoid (G.obj ⟨b⟩) := hG b.unop
    exact ⟨⟨a, c, asIso e⟩⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (∅ : Scheme.{u}))).obj ⟨b⟩ ⥤
        CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun k => (hobj b k.down.as).some
      map := fun {k k'} _ => (hiso b _ _).some.hom
      map_id := fun _ => (hsP b _ _).elim _ _
      map_comp := fun _ _ => (hsP b _ _).elim _ _ }
  have hE : ∀ b, (E b).IsEquivalence := by
    intro b
    have : (E b).Faithful := ⟨fun {k k'} a c _ => by
      have : Subsingleton (k ⟶ k') := inferInstanceAs (Subsingleton (k.down ⟶ k'.down))
      exact Subsingleton.elim _ _⟩
    have : (E b).Full := ⟨fun {k k'} _ => by
      let k0 : b.unop ⟶ (∅ : Scheme.{u}) := k.down.as
      have : IsEmpty b.unop := Function.isEmpty k0
      have h : k = k' :=
        ULift.down_injective (Discrete.ext ((isInitialOfIsEmpty (X := b.unop)).hom_ext _ _))
      exact ⟨eqToHom h, (hsP b _ _).elim _ _⟩⟩
    have : (E b).EssSurj := ⟨fun y => by
      let kX : b.unop ⟶ X := y.fst.down.as
      have : IsEmpty b.unop := Function.isEmpty kX
      let k : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (∅ : Scheme.{u}))).obj ⟨b⟩ :=
        ⟨⟨(isInitialOfIsEmpty (X := b.unop)).to (∅ : Scheme.{u})⟩⟩
      exact ⟨k, hiso b _ _⟩⟩
    exact {}
  let R : SpaceRep q t :=
    { space := yoneda.obj (∅ : Scheme.{u})
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj _
      equiv := E
      isEquivalence := hE
      naturality := fun {b b'} u => NatIso.ofComponents
        (fun k => (hiso b' _ _).some) (fun _ => (hsP b' _ _).elim _ _) }
  refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr
    ⟨⟨(∅ : Scheme.{u}), 𝟙 _, .of_isIso _⟩, ?_⟩⟩
  exact inferInstanceAs (Smooth (yoneda.preimage (𝟙 _ ≫ R.toBase)))

end HodgeAtoms.Stack
