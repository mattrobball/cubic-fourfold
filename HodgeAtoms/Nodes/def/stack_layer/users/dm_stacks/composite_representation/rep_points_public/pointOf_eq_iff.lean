module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf

/-! # Points of the algebraic space representing a 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
  {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)





theorem SpaceRep.pointOf_eq_iff {b : Scheme.{u}ᵒᵖ}
    {c d : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} :
    R.pointOf c = R.pointOf d ↔ Nonempty (c ≅ d) := by
  have := R.isEquivalence b
  constructor
  · intro h
    let i : (R.equiv b).inv.obj c ≅ (R.equiv b).inv.obj d :=
      ⟨homOfEq R.space (T := b.unop) h, homOfEq R.space (T := b.unop) h.symm,
        Discrete.hom_eq, Discrete.hom_eq⟩
    exact ⟨(R.equiv b).inv.preimageIso i⟩
  · rintro ⟨e⟩
    exact hom_eq R.space (T := b.unop) ((R.equiv b).inv.map e.hom)


end HodgeAtoms.Stack
