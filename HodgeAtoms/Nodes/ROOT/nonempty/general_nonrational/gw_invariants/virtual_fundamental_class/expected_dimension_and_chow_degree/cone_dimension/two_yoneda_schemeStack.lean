module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda

/-! # Two-Yoneda uniqueness for scheme stacks

Two strong transformations out of the stack of a scheme that are isomorphic on the identity
are isomorphic. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two strong transformations out of the stack of a scheme `B` whose values on the identity
of `B` are isomorphic are isomorphic. -/
noncomputable def strongTrans_iso_of_schemeStack_id {B : Scheme.{u}} {Z : SchPseudofunctor.{u}}
    (f g : (schemeStack B).toSchPseudofunctor ⟶ Z)
    (α : (f.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅ (g.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩) :
    f ≅ g := by
  refine strongTrans_iso_of_discrete
    (P := (schemeStack B).toSchPseudofunctor)
    (idB := ⟨⟨𝟙 B⟩⟩) (ptObj := fun U a => a.down.as) ?_ ?_ ?_ ?_ f g α
  · intro U a
    rcases a with ⟨⟨x⟩⟩
    change (⟨⟨x ≫ 𝟙 B⟩⟩ : ULift.{u+1} (Discrete (U.unop ⟶ B))) = ⟨⟨x⟩⟩
    rw [Category.comp_id]
  · intro U V u a
    rcases a with ⟨⟨x⟩⟩
    rfl
  · intro U a b k
    rcases a with ⟨⟨x⟩⟩
    rcases b with ⟨⟨y⟩⟩
    have hxy : x = y := Discrete.eq_of_hom k
    subst hxy
    rfl
  · intro U a b
    exact ⟨fun k l => by cases k; cases l; rfl⟩

end HodgeAtoms.Stack
