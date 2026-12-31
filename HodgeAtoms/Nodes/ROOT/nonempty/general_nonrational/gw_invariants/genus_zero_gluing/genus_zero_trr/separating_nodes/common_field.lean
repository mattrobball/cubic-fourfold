module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Objects with the same point over a common algebraically closed field -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- **A point in two images.** If a point of a stack is in the images of two maps of stacks, then over some algebraically
closed field there are objects of the two sources with isomorphic images. -/
theorem exists_common_object {X X' Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Z)
    (f' : StackInGroupoids.Hom X' Z) {p : StackPoints Z} (h : p ∈ Set.range (stackPointsMap f))
    (h' : p ∈ Set.range (stackPointsMap f')) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (z : X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
      (z' : X'.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      Nonempty ((f.app ⟨op (Spec (.of K))⟩).toFunctor.obj z ≅ (f'.app ⟨op (Spec (.of K))⟩).toFunctor.obj z') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep a
  obtain ⟨⟨S', hS', x'⟩, rfl⟩ := StackPoints.exists_rep b
  have e : StackPoints.mk (X := Z) ⟨S', hS', (f'.app ⟨op S'⟩).toFunctor.obj x'⟩ =
      StackPoints.mk ⟨S, hS, (f.app ⟨op S⟩).toFunctor.obj x⟩ :=
    (stackPointsMap_mk f' S' hS' x').symm.trans (hb.trans (stackPointsMap_mk f S hS x))
  obtain ⟨L, hL, j, i, ⟨t⟩⟩ :=
    StackPoints.rel_iff.1 (StackPoints.eqvGen_rel_iff.1 (StackPoints.mk_eq_mk.1 e))
  obtain ⟨k, hk, ⟨eK⟩⟩ := id hL
  let _ : Field k := hk.toField
  let W : Scheme.{u} := Spec (.of (AlgebraicClosure k))
  let ρ : W ⟶ L := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ eK.inv
  let F := Z.toSchPseudofunctor
  -- pulling back in two steps
  have two {S : Scheme.{u}} {X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Z) (i : L ⟶ S)
      (x : X.toSchPseudofunctor.obj ⟨op S⟩) :
      Nonempty ((f.app ⟨op W⟩).toFunctor.obj ((X.toSchPseudofunctor.map (i.op.toLoc ≫ ρ.op.toLoc)).toFunctor.obj x) ≅
        (F.map ρ.op.toLoc).toFunctor.obj ((F.map i.op.toLoc).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj x))) :=
    ⟨(Cat.Hom.toNatIso (f.naturality (i.op.toLoc ≫ ρ.op.toLoc))).app x ≪≫
      (Cat.Hom.toNatIso (F.mapComp i.op.toLoc ρ.op.toLoc)).app ((f.app ⟨op S⟩).toFunctor.obj x)⟩
  obtain ⟨u⟩ := two f i x
  obtain ⟨u'⟩ := two f' j x'
  exact ⟨AlgebraicClosure k, inferInstance, inferInstance, _, _,
    ⟨u ≪≫ (F.map ρ.op.toLoc).toFunctor.mapIso t.symm ≪≫ u'.symm⟩⟩

end HodgeAtoms.Stack
