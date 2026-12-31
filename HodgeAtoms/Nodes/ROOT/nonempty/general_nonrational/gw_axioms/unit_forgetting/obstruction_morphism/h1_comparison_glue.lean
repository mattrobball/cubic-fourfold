module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_pull_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_hom_ext

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- Local uniqueness over the fixed contraction makes the comparisons
compatible on overlaps and gives one global comparison. -/
theorem forgettingComparison_glue {n : ℕ} {S Z : Scheme.{u}}
    {X Y : Family n S}
    (r : (familyOf X).space.left.obj ⟶ yoneda.obj Z)
    (c : (familyOf Y).space.left.obj ⟶ yoneda.obj Z)
    {R : Sieve S} (hR : R ∈ Scheme.fppfTopology S)
    (hloc : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S), R g →
      ∃! a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj X ⟶
          ((markedCurveStack n).map g.op.toLoc).toFunctor.obj Y,
        (familyHom a).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c =
          pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r) :
    ∃! a : X ⟶ Y, (familyHom a).left.hom ≫ c = r := by
  have := markedCurveStack_isStack.{u} n
  let a := fun ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (hg : R g) => (hloc g hg).exists.choose
  have ha := fun ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (hg : R g) => (hloc g hg).exists.choose_spec
  obtain ⟨b, hb⟩ := Pseudofunctor.IsPrestack.exists_map_eq
    (F := markedCurveStack n) (M := X) (N := Y) hR a
    (fun _ g hg _ h k hk e => (hloc k hk).unique
      (forgettingPullHom_over r c g h k e (a g hg) (ha g hg)) (ha k hk))
  refine ⟨b, ?_, ?_⟩
  · apply forgettingHom_ext_fppf (familyOf X).space.hom.hom hR
    intro T g hg
    have h := ha g hg
    change (familyHom (a g hg)).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c = _ at h
    erw [← hb g hg, ← Category.assoc, familyHom_restrict_fst n g b, Category.assoc] at h
    exact h
  · intro d hd
    apply Pseudofunctor.IsPrestack.hom_ext (F := markedCurveStack n) hR
    intro T g hg
    rw [hb g hg]
    refine (hloc g hg).unique ?_ (ha g hg)
    erw [← Category.assoc, familyHom_restrict_fst n g d, Category.assoc, hd]
    rfl

end HodgeAtoms.Stack
