module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

/-- With a faithful component on the closed fibre, an isomorphism over the fixed
thickened base automatically respects the specified reduction. -/
theorem squareZeroLiftClass_eq_iff
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : StackInGroupoids.Hom X S)
    (g : X.toSchPseudofunctor.obj ⟨op T⟩) (h' : S.toSchPseudofunctor.obj ⟨op T'⟩)
    (γ : (p.app ⟨op T⟩).toFunctor.obj g ≅ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj h')
    (hp : (p.app ⟨op T⟩).toFunctor.Faithful) :
    let L := squareZeroLiftCategory i p g h' γ
    ∀ a b : L.α,
      Quotient.mk (isIsomorphicSetoid L.α) a = Quotient.mk (isIsomorphicSetoid L.α) b ↔
        ∃ e : a.fst ≅ b.fst, (p.app ⟨op T'⟩).toFunctor.map e.hom ≫ b.iso.hom.snd =
          a.iso.hom.snd := by
  intro L a b
  let P := CategoricalPullback.π₂ (p.app ⟨op T⟩).toFunctor
    (S.toSchPseudofunctor.map i.op.toLoc).toFunctor
  constructor
  · intro h
    obtain ⟨f⟩ : Nonempty (a ≅ b) := Quotient.exact h
    let e : a.fst ≅ b.fst := (CategoricalPullback.π₁ _ _).mapIso f
    refine ⟨e, ?_⟩
    have w := congrArg (fun k => P.map k) f.hom.w
    change (p.app ⟨op T'⟩).toFunctor.map e.hom ≫ b.iso.hom.snd =
      a.iso.hom.snd ≫ 𝟙 _ at w
    exact w.trans (Category.comp_id _)
  · rintro ⟨e, he⟩
    apply Quotient.sound
    refine ⟨CategoricalPullback.mkIso e (eqToIso (Subsingleton.elim a.snd b.snd)) ?_⟩
    apply P.map_injective
    change (p.app ⟨op T'⟩).toFunctor.map e.hom ≫ b.iso.hom.snd = a.iso.hom.snd ≫ 𝟙 _
    exact he.trans (Category.comp_id _).symm

end HodgeAtoms.Stack
