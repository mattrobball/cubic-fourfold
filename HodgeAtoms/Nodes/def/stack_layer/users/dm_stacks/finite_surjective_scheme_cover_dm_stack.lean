module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.RepresentedBy
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Finite surjective scheme covers of separated finite-type Deligne–Mumford stacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`IsFiniteSurjectiveSchemeCoverDMStack` (stated there over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A finite surjective scheme cover of a stack `X` over `B` that is Deligne–Mumford, separated and
of finite type over `B`: a scheme `Z` over `B`, separated and of finite type over `B`, with a
morphism `p : Z ⟶ X` over `B` such that every base change `Z ×_X h_T` by a scheme `T` is represented
by a scheme with finite projection to `T`, and `p` is surjective. -/
@[blueprint "def.stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack"]
def IsFiniteSurjectiveSchemeCoverDMStack {B : Scheme.{u}} (X : StackOver B) (Z : Over B)
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) X) :
    Prop :=
  IsDeligneMumford X.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
    IsSeparated Z.hom ∧ LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧
    IsRepresentableWith
      (fun Y _T q => Y.IsRepresentable ∧
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p.left

end HodgeAtoms.Stack
