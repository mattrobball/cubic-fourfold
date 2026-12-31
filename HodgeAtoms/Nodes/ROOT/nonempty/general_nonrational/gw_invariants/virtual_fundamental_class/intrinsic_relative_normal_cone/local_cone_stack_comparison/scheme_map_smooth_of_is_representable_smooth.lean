module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme morphism whose induced 1-morphism of scheme stacks is representable by algebraic
spaces with smooth projections is smooth: read the smoothness on the identity test and on an
étale presentation. -/
@[blueprint "scheme_map_smooth_of_is_representable_smooth"]
theorem schemeMap_smooth_of_isRepresentableSmooth {V T0 : Scheme.{u}} (k : V ⟶ T0)
    (h : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor)) :
    Smooth k := by
  classical
  let f := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) :
    (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor)
  let t : (schemeStack T0).toSchPseudofunctor.StrongTrans
      (schemeStack T0).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 T0))
  obtain ⟨R₀, hR₀⟩ := h.2.2 T0 t
  have thinT0 : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  have thinV : ∀ (b : Scheme.{u}ᵒᵖ) (x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
      (α β : x ⟶ y), α = β := fun b x y α β => by
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
  let categoryV (b : Scheme.{u}ᵒᵖ) :
      Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b))) :=
    CategoryTheory.uliftCategory.{u, u, u + 1} (Discrete ((yoneda.obj V).obj b))
  let categoryT0 (b : Scheme.{u}ᵒᵖ) :
      Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b))) :=
    CategoryTheory.uliftCategory.{u, u, u + 1} (Discrete ((yoneda.obj T0).obj b))
  let pullbackCategory (b : Scheme.{u}ᵒᵖ) :
      Category.{u, u + 1}
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :=
    @CategoryTheory.Limits.CategoricalPullback.instCategory _ _ _
      (categoryV b) (categoryT0 b) (categoryT0 b)
      (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let eqv (b : Scheme.{u}ᵒᵖ) := by
    letI : Category.{u, u + 1} ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b⟩) := by
      change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)))
      exact categoryV b
    letI : Category.{u, u + 1} ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩) := by
      change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)))
      exact categoryV b
    letI : Category.{u, u + 1} ((schemeStack T0).toSchPseudofunctor.obj ⟨b⟩) := by
      change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj T0).obj b)))
      exact categoryT0 b
    letI : Category.{u, u + 1}
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := pullbackCategory b
    exact (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b⟩ ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor from
    { obj := fun x =>
        { fst := (ULift.up (Discrete.mk x.down.as) : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)
          snd := (ULift.up (Discrete.mk (x.down.as ≫ k)) :
            (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩)
          iso := eqToIso (show
            ((f.app ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk x.down.as) : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩)) =
              ((t.app ⟨b⟩).toFunctor.obj
                (ULift.up (Discrete.mk (x.down.as ≫ k)) :
                  (schemeStack T0).toSchPseudofunctor.obj ⟨b⟩)) by
            change ULift.up (Discrete.mk (x.down.as ≫ k)) =
              ULift.up (Discrete.mk ((x.down.as ≫ k) ≫ 𝟙 T0))
            simp) }
      map := fun {x y} α => by
        obtain rfl : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom α)
        exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} α β => by
        obtain rfl : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom α)
        obtain rfl : x = z := by
          rcases x with ⟨⟨x⟩⟩; rcases z with ⟨⟨z⟩⟩
          exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom β)
        simp })
  let heqv : ∀ b, (eqv b).IsEquivalence := fun b => by
    letI : Category.{u, u + 1} ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b⟩) := by
      change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)))
      exact categoryV b
    letI : Category.{u, u + 1}
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := pullbackCategory b
    have : (eqv b).Faithful := ⟨fun {x y} α β _ => thinV b x y α β⟩
    have : (eqv b).Full := ⟨fun {x y} α => by
      have hfst : x.down.as = y.down.as := hom_eq (yoneda.obj V) α.fst
      rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
      dsimp at hfst
      subst hfst
      exact ⟨𝟙 _, CategoricalPullback.hom_ext (thinV b _ _ _ _) (thinT0 b _ _ _ _)⟩⟩
    have : (eqv b).EssSurj := ⟨fun z => by
      have hcomm : z.fst.down.as ≫ k = z.snd.down.as := by
        have hcomm' := hom_eq (yoneda.obj T0) z.iso.hom
        change z.fst.down.as ≫ k = z.snd.down.as ≫ 𝟙 T0 at hcomm'
        simpa using hcomm'
      let x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b⟩ := z.fst
      refine ⟨x, ⟨CategoricalPullback.mkIso
        (eqToIso (show ((eqv b).obj x).fst = z.fst from rfl))
        (eqToIso (by
          change ULift.up (Discrete.mk (z.fst.down.as ≫ k)) = z.snd
          rw [hcomm]
          rfl))
        (thinT0 b _ _ _ _)⟩⟩⟩
    exact {}
  let R : SpaceRep f t :=
    { space := yoneda.obj V
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj V
      equiv := eqv
      isEquivalence := heqv
      naturality := fun {b b'} u => by
        letI : Category.{u, u + 1} ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b⟩) := by
          change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b)))
          exact categoryV b
        letI : Category.{u, u + 1} ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨b'⟩) := by
          change Category.{u, u + 1} (ULift.{u + 1} (Discrete ((yoneda.obj V).obj b')))
          exact categoryV b'
        letI : Category.{u, u + 1}
            (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := pullbackCategory b
        letI : Category.{u, u + 1}
            (CategoricalPullback (f.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor) := pullbackCategory b'
        exact NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso
            (eqToIso (by
              change ULift.up (Discrete.mk (u.unop ≫ x.down.as)) =
                ULift.up (Discrete.mk (u.unop ≫ x.down.as))
              rfl))
            (eqToIso (by
              change ULift.up (Discrete.mk ((u.unop ≫ x.down.as) ≫ k)) =
                ULift.up (Discrete.mk (u.unop ≫ x.down.as ≫ k))
              rw [Category.assoc]))
            (thinT0 b' _ _ _ _))
          (fun _ => CategoricalPullback.hom_ext (thinV b' _ _ _ _) (thinT0 b' _ _ _ _))
      }
  have htoBase : R.toBase = yoneda.map k := by
    ext b x
    rfl
  have hProperty : IsSpaceProperty (HoldsViaSome @Smooth) := Or.inl rfl
  have hSmoothR : HoldsViaSome @Smooth R.toBase :=
    (representation_invariance hProperty R₀ R).mp hR₀
  rw [htoBase] at hSmoothR
  exact (scheme_agreement k).1.mp hSmoothR

end HodgeAtoms.Stack
