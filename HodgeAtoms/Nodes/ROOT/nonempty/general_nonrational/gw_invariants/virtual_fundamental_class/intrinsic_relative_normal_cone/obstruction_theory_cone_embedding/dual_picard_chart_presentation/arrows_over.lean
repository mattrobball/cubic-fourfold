module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.action_arrow

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For a map `f` on scheme morphisms into `G ⊗ C` over a common base, if `f` is bijective on
the base where the two targets agree, and every value of `f` has matching base, then `f` is
bijective everywhere. -/
theorem actionGroupoidArrowBijective_of_over
    {U : Scheme.{u}} (G C : Over U) (a : G ⊗ C ⟶ C) (T : Scheme.{u})
    (x y : T ⟶ C.left) {D : Type*}
    (f : {u : T ⟶ (G ⊗ C).left //
      u ≫ (snd G C).left = x ∧ u ≫ a.left = y} → D)
    (hbase : D → x ≫ C.hom = y ≫ C.hom)
    (hover : ∀ h : y ≫ C.hom = x ≫ C.hom,
      let T' := Over.mk (x ≫ C.hom)
      let X : T' ⟶ C := Over.homMk x rfl
      let Y : T' ⟶ C := Over.homMk y h
      Function.Bijective (fun g : {g : T' ⟶ G // lift g X ≫ a = Y} =>
        f ⟨(lift g.1 X).left, congrArg (fun t : T' ⟶ C => t.left) (lift_snd g.1 X),
          congrArg (fun t : T' ⟶ C => t.left) g.2⟩)) :
    Function.Bijective f := by
  by_cases h : y ≫ C.hom = x ≫ C.hom
  · let T' : Over U := Over.mk (x ≫ C.hom)
    let X : T' ⟶ C := Over.homMk x rfl
    let Y : T' ⟶ C := Over.homMk y h
    let P : {g : T' ⟶ G // lift g X ≫ a = Y} →
        {u : T ⟶ (G ⊗ C).left // u ≫ (snd G C).left = x ∧ u ≫ a.left = y} :=
      fun g => ⟨(lift g.1 X).left, congrArg (fun t : T' ⟶ C => t.left) (lift_snd g.1 X),
        congrArg (fun t : T' ⟶ C => t.left) g.2⟩
    have hP : Function.Bijective P := actionGroupoidArrowBijective G C T' a X Y
    have hcomp : Function.Bijective (f ∘ P) := hover h
    exact (Function.Bijective.of_comp_iff f hP).mp hcomp
  · constructor
    · intro a b _
      exact False.elim (h (hbase (f a)).symm)
    · intro d
      exact False.elim (h (hbase d).symm)

end HodgeAtoms.Stack
