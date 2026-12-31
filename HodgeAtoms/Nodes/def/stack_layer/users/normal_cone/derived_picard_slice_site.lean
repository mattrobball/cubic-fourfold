module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_weak_sheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_locally_bijective

@[expose] public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The sheaf-theoretic hypotheses for the Picard construction on a slice site. -/
@[blueprint "derived_picard_slice_site"]
theorem derivedPicard_sliceSite {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [Abelian (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    (∀ U : C, Nonempty (Abelian (Sheaf (J.over U) AddCommGrpCat.{w}))) ∧
    (∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)) ∧
    (∀ (U : C) (V : Over U),
      ((J.over U).over V).WEqualsLocallyBijective (Type w)) := by
  constructor
  · exact derivedPicard_sliceSite_abelian J
  constructor
  · exact derivedPicard_sliceSite_iteratedWeakSheafify (A := Type w) J
  · exact derivedPicard_sliceSite_iteratedLocallyBijective J

end HodgeAtoms.Stack
