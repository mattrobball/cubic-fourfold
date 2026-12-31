module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of any morphism of schemes, as a morphism of discrete pseudofunctors on schemes,
is representable by algebraic spaces. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable.finite_scheme_diagonal"]
theorem finiteSchemeDiagonal_isRepresentableWith {U S : Scheme.{u}} (φ : U ⟶ S) :
    IsRepresentableWith (fun _ _ _ => True)
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    infer_instance
  · intro b
    infer_instance
  · intro T t
    let tmap : yoneda.obj T ⟶ yoneda.obj (pullback.diagonalObj φ) :=
      { app := fun b => TypeCat.ofHom fun x =>
          ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as
        naturality := fun b b' u => by
          ext x
          exact hom_eq (yoneda.obj (pullback.diagonalObj φ))
            ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨x⟩⟩) }
    let t' : T ⟶ pullback.diagonalObj φ := yoneda.preimage tmap
    have ht' : yoneda.map t' = tmap := yoneda.map_preimage _
    have ht'app (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ T) :
        (yoneda.map t').app b x = tmap.app b x := by
      rw [ht']
    let Q : Scheme.{u} := pullback (pullback.diagonal φ) t'
    have thinT0 : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack (pullback.diagonalObj φ)).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
      fun b x y α β => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj (pullback.diagonalObj φ)).obj b)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj (pullback.diagonalObj φ)).obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
    have thinV : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
      fun b x y α β => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
    have thinT : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (α β : x ⟶ y), α = β :=
      fun b x y α β => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
    have thinQ : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩) (α β : x ⟶ y), α = β :=
      fun b x y α β => by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj Q).obj b)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj Q).obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) α β
    let eqv (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩ ⥤
          CategoricalPullback
            ((Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ))).app
              ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := (ULift.up (Discrete.mk (x.down.as ≫ pullback.fst (pullback.diagonal φ) t')) :
              (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)
            snd := (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd (pullback.diagonal φ) t')) :
              (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
            iso := eqToIso (by
              apply ULift.ext
              apply Discrete.ext
              change (x.down.as ≫ pullback.fst (pullback.diagonal φ) t') ≫ pullback.diagonal φ =
                ((t.app ⟨b⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd (pullback.diagonal φ) t')))).down.as
              calc
                (x.down.as ≫ pullback.fst (pullback.diagonal φ) t') ≫ pullback.diagonal φ =
                    (x.down.as ≫ pullback.snd (pullback.diagonal φ) t') ≫ t' := by
                  rw [Category.assoc, Category.assoc, pullback.condition]
                _ = (yoneda.map t').app b
                    (x.down.as ≫ pullback.snd (pullback.diagonal φ) t') := by
                  rw [yoneda_map_app]
                  rfl
                _ = tmap.app b
                    (x.down.as ≫ pullback.snd (pullback.diagonal φ) t') := ht'app b _
                _ = ((t.app ⟨b⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (x.down.as ≫ pullback.snd (pullback.diagonal φ) t')))).down.as := rfl) }
        map := fun {x y} k => by
          obtain rfl : x = y := by
            rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
            exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
          exact 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun {x y z} k l => by
          obtain rfl : x = y := by
            rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
            exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom k)
          obtain rfl : x = z := by
            rcases x with ⟨⟨x⟩⟩; rcases z with ⟨⟨z⟩⟩
            exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom l)
          simp }
    have heqv : ∀ b, (eqv b).IsEquivalence := fun b => by
      have : (eqv b).Faithful := ⟨fun {x y} k l _ => thinQ b x y k l⟩
      have : (eqv b).Full := ⟨fun {x y} k => by
        have hfst : x.down.as ≫ pullback.fst (pullback.diagonal φ) t' =
            y.down.as ≫ pullback.fst (pullback.diagonal φ) t' := hom_eq (yoneda.obj U) k.fst
        have hsnd : x.down.as ≫ pullback.snd (pullback.diagonal φ) t' =
            y.down.as ≫ pullback.snd (pullback.diagonal φ) t' := hom_eq (yoneda.obj T) k.snd
        have hxy : x.down.as = y.down.as := pullback.hom_ext hfst hsnd
        rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
        dsimp at hxy; subst hxy
        exact ⟨𝟙 _, CategoricalPullback.hom_ext (thinV b _ _ _ _) (thinT b _ _ _ _)⟩⟩
      have : (eqv b).EssSurj := ⟨fun z => by
        have hcomm : z.fst.down.as ≫ pullback.diagonal φ = z.snd.down.as ≫ t' := by
          have h1 : z.fst.down.as ≫ pullback.diagonal φ = tmap.app b z.snd.down.as := by
            exact hom_eq (yoneda.obj (pullback.diagonalObj φ)) z.iso.hom
          calc
            z.fst.down.as ≫ pullback.diagonal φ =
                tmap.app b z.snd.down.as := h1
            _ = (yoneda.map t').app b z.snd.down.as := ht'app b z.snd.down.as |>.symm
            _ = z.snd.down.as ≫ t' := by rw [yoneda_map_app]; rfl
        let x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (pullback.lift z.fst.down.as z.snd.down.as hcomm))
        refine ⟨x, ⟨CategoricalPullback.mkIso
          (eqToIso (by
            change ULift.up (Discrete.mk
              (pullback.lift _ _ _ ≫ pullback.fst (pullback.diagonal φ) t')) = z.fst
            rw [pullback.lift_fst]; rfl))
          (eqToIso (by
            change ULift.up (Discrete.mk
              (pullback.lift _ _ _ ≫ pullback.snd (pullback.diagonal φ) t')) = z.snd
            rw [pullback.lift_snd]; rfl))
          (thinT0 b _ _ _ _)⟩⟩⟩
      exact {}
    let R : SpaceRep
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ))) t :=
      { space := yoneda.obj Q
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj Q
        equiv := eqv
        isEquivalence := heqv
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso
            (eqToIso (by
              change ULift.up (Discrete.mk
                ((u.unop ≫ x.down.as) ≫ pullback.fst (pullback.diagonal φ) t')) =
                ULift.up (Discrete.mk
                  (u.unop ≫ x.down.as ≫ pullback.fst (pullback.diagonal φ) t'))
              rw [Category.assoc]))
            (eqToIso (by
              change ULift.up (Discrete.mk
                ((u.unop ≫ x.down.as) ≫ pullback.snd (pullback.diagonal φ) t')) =
                ULift.up (Discrete.mk
                  (u.unop ≫ x.down.as ≫ pullback.snd (pullback.diagonal φ) t'))
              rw [Category.assoc]))
            (thinT0 b' _ _ _ _))
          (fun _ => CategoricalPullback.hom_ext (thinV b' _ _ _ _) (thinT b' _ _ _ _)) }
    exact ⟨R, trivial⟩

end HodgeAtoms.Stack
