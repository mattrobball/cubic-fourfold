module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-! # Representations of a fibre product of schemes

For morphisms of schemes `g : X ⟶ T` and `t : T' ⟶ T` (all schemes of a universe `u`, no base),
every representation of the 2-fibre product `h_X ×_{h_T} h_{T'}` (of the maps of discrete stacks
induced by `g` and `t`) by an algebraic space has representing space isomorphic to the functor of
points of the scheme pullback `X ×_T T'`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- For morphisms of schemes `g : X ⟶ T` and `t : T' ⟶ T`, every representation `R` of the
2-fibre product of the strong transformations `h_X ⟶ h_T` and `h_{T'} ⟶ h_T` induced by `g` and
`t` (TauCeti's `Pseudofunctor.ofPresheafMap` of the Yoneda maps, on the discrete pseudofunctors)
has representing space isomorphic to the functor of points of `X ×_T T'`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.child2"]
theorem scheme_pullback_represents_every_space_representation_component
    {X T T' : Scheme.{u}} (g : X ⟶ T) (t : T' ⟶ T)
    (R : SpaceRep (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map g))
      (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map t))) :
    Nonempty (R.space ≅ yoneda.obj (pullback g t)) := by
  classical
  have sub : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))) (p q : M ⟶ N), p = q :=
    fun _ _ _ _ p q => Subsingleton.elim p q
  let isoEq : ∀ (F : SchemePresheaf.{u}) (T : Scheme.{u})
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op T))}, pt F M = pt F N → (M ≅ N) :=
    fun F T _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F T _ _ _ _, sub F T _ _ _ _⟩
  let k : R.space ⟶ yoneda.obj X :=
    { app := fun b => TypeCat.ofHom fun x =>
        pt (yoneda.obj X) (T := b.unop) ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst
      naturality := by
        intro b b' u
        ext x
        exact (hom_eq (yoneda.obj X) ((R.naturality u).hom.app
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst).trans
          (pt_map (yoneda.obj X) u.unop _) }
  have hPB : IsPullback k R.toBase (yoneda.map g) (yoneda.map t) := by
    refine IsPullback.of_forall_isPullback_app fun b => ?_
    have := R.isEquivalence b
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      exact hom_eq (yoneda.obj T) ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.hom
    · rintro x y ⟨h₁, h₂⟩
      let n : (R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩) ⟶
        (R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨y⟩⟩) :=
        { fst := homOfEq (yoneda.obj X) h₁
          snd := homOfEq (yoneda.obj T') h₂
          w := sub (yoneda.obj T) b.unop _ _ _ _ }
      exact hom_eq R.space ((R.equiv b).preimage n)
    · intro x y hxy
      let c : CategoricalPullback
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map g)).app ⟨b⟩).toFunctor
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map t)).app ⟨b⟩).toFunctor :=
        ⟨(show ULift.{u + 1} (Discrete ((yoneda.obj X).obj b)) from ⟨⟨x⟩⟩),
          (show ULift.{u + 1} (Discrete ((yoneda.obj T').obj b)) from ⟨⟨y⟩⟩),
          isoEq (yoneda.obj T) b.unop hxy⟩
      let i := (R.equiv b).asEquivalence.counitIso.app c
      exact ⟨pt R.space (T := b.unop) ((R.equiv b).asEquivalence.inverse.obj c),
        hom_eq (yoneda.obj X) i.hom.fst, hom_eq (yoneda.obj T') i.hom.snd⟩
  have hPB' : IsPullback (yoneda.map (pullback.fst g t)) (yoneda.map (pullback.snd g t))
      (yoneda.map g) (yoneda.map t) := by
    refine IsPullback.of_forall_isPullback_app fun b => ?_
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext w
      show w ≫ pullback.fst g t ≫ g = w ≫ pullback.snd g t ≫ t
      rw [pullback.condition]
    · rintro x y ⟨h₁, h₂⟩
      exact pullback.hom_ext h₁ h₂
    · intro x y hxy
      exact ⟨pullback.lift x y hxy, pullback.lift_fst x y hxy, pullback.lift_snd x y hxy⟩
  have h := hPB.isoPullback.trans hPB'.isoPullback.symm
  exact ⟨h⟩

end HodgeAtoms.Stack
