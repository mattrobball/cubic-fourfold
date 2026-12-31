module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

/-! # Representable immersions of stacks from fibre data

A morphism of stacks whose base change to every scheme has unique morphisms over the scheme
and is a locally closed subscheme of it is representable by algebraic spaces whose projections
to every test scheme are immersions.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
/-- Restriction of an object of a stack along a morphism of test schemes. -/
local notation "res" Z:max g:max z:max =>
  (((StackInGroupoids.toSchPseudofunctor Z).map (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj
    z)

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- A morphism from a stack to the stack of a scheme commutes with restriction of sections. -/
private theorem pt_res_immersion {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
    (p : Z.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) {V V' : Scheme.{u}}
    (g : V' ⟶ V) (z : Z.toSchPseudofunctor.obj ⟨op V⟩) :
    (pt ((p.app ⟨op V'⟩).toFunctor.obj (res Z g z)) : V' ⟶ T) =
      g ≫ (pt ((p.app ⟨op V⟩).toFunctor.obj z) : V ⟶ T) :=
  Pseudofunctor.ofPresheaf.eq_of_hom ((p.naturality g.op.toLoc).hom.toNatTrans.app z)

/-- A morphism of stacks whose base change to every scheme has unique morphisms over the scheme
and is a locally closed subscheme of it is representable with immersion projections. -/
theorem isRepresentableWith_isImmersion_of_fibres {A B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B)
    (h : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
        B.toSchPseudofunctor), ∃ (O : T.Opens) (Z : Scheme.{u}) (z : Z ⟶ O.toScheme),
        IsClosedImmersion z ∧
      (∀ (V : Scheme.{u})
          (w w' : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj w) :
            V ⟶ T) =
          pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj w') →
          Nonempty (Unique (w ⟶ w'))) ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ T),
        (∃ w : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
          (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj w) :
            V ⟶ T) = a) ↔ ∃ v : V ⟶ Z, v ≫ z ≫ O.ι = a) :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsImmersion q) f := by
  refine ⟨fun T => A.isGroupoid T, fun T => B.isGroupoid T, fun T t => ?_⟩
  obtain ⟨O, Z, z, hz, uniq, img⟩ := h T t
  have ex : ∀ (V : Scheme.{u}) (v : V ⟶ Z),
      ∃ w : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩,
        (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj w) :
          V ⟶ T) = v ≫ z ≫ O.ι := fun V v => by
    refine (img V _).mpr ⟨v, rfl⟩
  choose w hw using ex
  have sub : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      Subsingleton (x ⟶ y) := fun V x y => ⟨fun m n => by
    obtain ⟨u⟩ := uniq V x y (Pseudofunctor.ofPresheaf.eq_of_hom
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.map m))
    exact (u.uniq m).trans (u.uniq n).symm⟩
  have iso : ∀ (V : Scheme.{u}) (x y : (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨op V⟩),
      (pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj x) :
          V ⟶ T) =
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨op V⟩).toFunctor.obj y) →
      Nonempty (x ≅ y) := fun V x y e => by
    obtain ⟨u⟩ := uniq V x y e
    have := (twoFibreProductStack f t).isGroupoid V
    exact ⟨asIso u.default⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩ ⥤
      (twoFibreProductStack f t).toSchPseudofunctor.obj ⟨b⟩ := fun b =>
    { obj := fun v => w b.unop (pt v)
      map := fun {v v'} m => eqToHom (congrArg (w b.unop) (Pseudofunctor.ofPresheaf.eq_of_hom m))
      map_id := fun _ => (sub _ _ _).elim _ _
      map_comp := fun _ _ => (sub _ _ _).elim _ _ }
  have hE : ∀ b, (E b).IsEquivalence := fun b => by
    have : (E b).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : (E b).Full := ⟨fun {v v'} m => by
      have e := Pseudofunctor.ofPresheaf.eq_of_hom
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.map m)
      have e' : (pt v : b.unop ⟶ Z) = pt v' :=
        (cancel_mono (z ≫ O.ι)).mp ((hw _ _).symm.trans (e.trans (hw _ _)))
      exact ⟨Pseudofunctor.ofPresheaf.homMk e', (sub _ _ _).elim _ _⟩⟩
    have : (E b).EssSurj := ⟨fun y => by
      let a : b.unop ⟶ T :=
        pt (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj y)
      obtain ⟨v, hv⟩ := (img b.unop a).mp ⟨y, rfl⟩
      exact ⟨(Pseudofunctor.ofPresheaf.objEquiv b).symm v,
        iso b.unop _ _ ((hw _ _).trans hv)⟩⟩
    exact { }
  have nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ∀ x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩,
      Nonempty ((E b').obj (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).map
          v.toLoc).toFunctor.obj x) ≅
        ((twoFibreProductStack f t).toSchPseudofunctor.map v.toLoc).toFunctor.obj ((E b).obj x)) :=
    fun {b b'} v x => by
      refine iso b'.unop _ _ ?_
      refine (hw _ _).trans (Eq.trans ?_ (pt_res_immersion
        (Z := twoFibreProductStack f t)
        (p := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) v.unop ((E b).obj x)).symm)
      refine Eq.trans ?_ (congrArg (v.unop ≫ ·) (hw _ _).symm)
      exact Category.assoc _ _ _
  let R : SpaceRep f t :=
    { space := yoneda.obj Z
      isAlgebraicSpace := (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z).property
      equiv := E
      isEquivalence := hE
      naturality := fun v => NatIso.ofComponents (fun x => (nat v x).some)
        (fun _ => (sub _ _ _).elim _ _) }
  have hR : R.toBase = yoneda.map (z ≫ O.ι) := by
    ext b v
    exact hw b.unop v
  refine ⟨R, ?_⟩
  rw [hR]
  exact MorphismProperty.relative_map (F := yoneda)
    (show IsImmersion (z ≫ O.ι) from inferInstance)

end HodgeAtoms.Stack
