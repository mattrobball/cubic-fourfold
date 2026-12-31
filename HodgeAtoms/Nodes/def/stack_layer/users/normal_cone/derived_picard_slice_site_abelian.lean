module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_weak_sheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_locally_bijective

@[expose] public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

@[blueprint "derived_picard_slice_site_abelian"]
theorem derivedPicard_sliceSite_abelian {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    ∀ U : C, Nonempty (Abelian (Sheaf (J.over U) AddCommGrpCat.{w})) := by
  intro U
  letI : ∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w) :=
    derivedPicard_sliceSite_iteratedWeakSheafify (A := Type w) J U
  letI : ∀ V : Over U,
      ((J.over U).over V).WEqualsLocallyBijective (Type w) :=
    derivedPicard_sliceSite_iteratedLocallyBijective.{w, v, u} J U
  have h : HasSheafify (J.over U) AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices.{max u v, v, w}
      (C := Over U) (J := J.over U)).1
  letI : HasSheafify (J.over U) AddCommGrpCat.{w} := h
  exact ⟨inferInstance⟩

end HodgeAtoms.Stack
