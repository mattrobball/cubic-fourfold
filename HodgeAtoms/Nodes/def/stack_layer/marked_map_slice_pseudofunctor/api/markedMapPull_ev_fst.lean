module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Evaluation of a pulled-back marked map lies over the original evaluation. -/
theorem markedMapPull_ev_fst {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    {A B : Over S} (a : B ⟶ A) (X : MarkedMapObject sY A.hom n) (i : Fin n) :
    ((markedMapPull sY n a).obj X).of.obj.ev i ≫ pullback.fst sY B.hom =
      a.left ≫ X.of.obj.ev i ≫ pullback.fst sY A.hom := by
  have hobj :
      ((markedMapPull sY n a).obj X).of.obj =
        (X.of.obj.pullback a.left).postcomp
          (pullback.map (pullback.snd sY A.hom) a.left sY B.hom
            (pullback.fst sY A.hom) (𝟙 B.left) A.hom
            (by simp [pullback.condition]) (by simp))
          (by simp) := by
    rfl
  rw [hobj, PrestableMap.postcomp_ev, Category.assoc, pullback.lift_fst,
    PrestableMap.pullback_ev_fst_assoc]

end HodgeAtoms.Stack
