module

public import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.objectwise_common_stage_bicolimit

/-!
# Operations on common-stage representatives

For a diagram `D` of stacks in groupoids indexed by a category `I`, a common-stage representative
(`ObjectwiseBicolimitHomRep`) of a morphism from `(i, x)` to `(j, y)` at an object `U` of the site
is a stage `k` with arrows from `i` and `j` and a morphism at stage `k`. This file defines the
operations used to build the objectwise filtered bicolimit category: passing a representative to
a later stage, composing two representatives at a common later stage (and, for a filtered index
category, at a chosen one), and the representatives of the comparison isomorphisms along an
arrow of `I`.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.ObjectwiseBicolimitHomRep

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable {J : GrothendieckTopology C}
variable {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J}

/-- A representative passed to a later stage along `p`. -/
def pastRep {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    ObjectwiseBicolimitHomRep J D U i j x y where
  k := m
  fi := r.fi ≫ p
  fj := r.fj ≫ p
  mor := past r.fi r.fj p r.mor

/-- The stage of a representative passed to a later stage `m` is `m`. -/
@[simp] theorem pastRep_k {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    (r.pastRep p).k = m := by rfl

/-- A representative passed to a later stage along `p`, written as a structure. -/
theorem pastRep_eq {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    r.pastRep p = ⟨m, r.fi ≫ p, r.fj ≫ p, past r.fi r.fj p r.mor⟩ := by rfl

/-- The composite of two representatives at a given common later stage `m`, reached by `p` and
`q` along which the two middle arrows agree. -/
def compAt {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    ObjectwiseBicolimitHomRep J D U i l x z' where
  k := m
  fi := r.fi ≫ p
  fj := s.fj ≫ q
  mor := past r.fi r.fj p r.mor ≫
    eqToHom (congrArg (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h) ≫
    past s.fi s.fj q s.mor

/-- The stage of the composite at a common later stage `m` is `m`. -/
@[simp] theorem compAt_k {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    (compAt r s m p q h).k = m := by rfl

/-- The composite at a common later stage, written as a structure. -/
theorem compAt_eq {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    compAt r s m p q h = ⟨m, r.fi ≫ p, s.fj ≫ q, past r.fi r.fj p r.mor ≫
      eqToHom (congrArg (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h) ≫
      past s.fi s.fj q s.mor⟩ := by rfl

/-- The representative of the inverse comparison along `f : i ⟶ j`, from `(i, x)` to
`(j, f x)`: stage `j`, arrows `f` and the identity, and the inverse unit comparison of `D`. -/
def compareInvRep {U : C} {i j : I} (f : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ObjectwiseBicolimitHomRep J D U i j x (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) where
  k := j
  fi := f
  fj := 𝟙 j
  mor := ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
    (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)

/-- The representative of the comparison along `f : i ⟶ j`, from `(j, f x)` to `(i, x)`:
stage `j`, arrows the identity and `f`, and the unit comparison of `D`. -/
def compareHomRep {U : C} {i j : I} (f : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ObjectwiseBicolimitHomRep J D U j i (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) x where
  k := j
  fi := 𝟙 j
  fj := f
  mor := ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
    (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)

/-- The inverse comparison representative, written as a structure. -/
theorem compareInvRep_eq {U : C} {i j : I} (f : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    compareInvRep (J := J) (D := D) f x = ⟨j, f, 𝟙 j,
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ := by rfl

/-- The comparison representative, written as a structure. -/
theorem compareHomRep_eq {U : C} {i j : I} (f : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    compareHomRep (J := J) (D := D) f x = ⟨j, 𝟙 j, f,
      ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ := by rfl

/-- The stage of the inverse comparison representative along `f : i ⟶ j` is `j`. -/
@[simp] theorem compareInvRep_k {U : C} {i j : I} (f : i ⟶ j)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) : (compareInvRep (J := J) (D := D) f x).k = j := by rfl

/-- The stage of the comparison representative along `f : i ⟶ j` is `j`. -/
@[simp] theorem compareHomRep_k {U : C} {i j : I} (f : i ⟶ j)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) : (compareHomRep (J := J) (D := D) f x).k = j := by rfl

section Filtered

variable [IsFiltered I]

/-- A chosen common later stage for composing `r` with `s`. -/
noncomputable def joinStage {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') : I :=
  IsFiltered.coeq (r.fj ≫ IsFiltered.leftToMax r.k s.k) (s.fi ≫ IsFiltered.rightToMax r.k s.k)

/-- The arrow from the stage of `r` to the chosen join. -/
noncomputable def joinLeft {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') : r.k ⟶ joinStage r s :=
  IsFiltered.leftToMax r.k s.k ≫
    IsFiltered.coeqHom (r.fj ≫ IsFiltered.leftToMax r.k s.k)
      (s.fi ≫ IsFiltered.rightToMax r.k s.k)

/-- The arrow from the stage of `s` to the chosen join. -/
noncomputable def joinRight {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') : s.k ⟶ joinStage r s :=
  IsFiltered.rightToMax r.k s.k ≫
    IsFiltered.coeqHom (r.fj ≫ IsFiltered.leftToMax r.k s.k)
      (s.fi ≫ IsFiltered.rightToMax r.k s.k)

/-- The two middle arrows agree at the chosen common later stage. -/
theorem join_spec {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') :
    r.fj ≫ joinLeft r s = s.fi ≫ joinRight r s := by
  unfold joinLeft joinRight joinStage
  rw [← Category.assoc, ← Category.assoc]
  exact IsFiltered.coeq_condition (r.fj ≫ IsFiltered.leftToMax r.k s.k)
    (s.fi ≫ IsFiltered.rightToMax r.k s.k)

/-- The composite of two representatives at the chosen common later stage. -/
noncomputable def compRep {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') :
    ObjectwiseBicolimitHomRep J D U i l x z' :=
  compAt r s (joinStage r s) (joinLeft r s) (joinRight r s) (join_spec r s)

/-- The composite at the chosen stage is the composite at a common later stage. -/
theorem compRep_eq {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z') :
    compRep r s = compAt r s (joinStage r s) (joinLeft r s) (joinRight r s) (join_spec r s) := by
  rfl

end Filtered

end HodgeAtoms.ObjectwiseBicolimitHomRep
