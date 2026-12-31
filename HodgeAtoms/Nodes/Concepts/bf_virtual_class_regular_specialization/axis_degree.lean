module

import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFactorizationChain
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Group the strict branches above one axis component. The first
parameter contributes its order and the second its principal cycle. -/
theorem strictAxis_pushforward (k : Type u) [Field k] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p] (x : Y) (hx : coheight x = 1)
    (s : Y.functionFieldˣ) (t : (cycleComponent Y x).functionFieldˣ)
    [Fintype {y : X // p y = x}]
    (π : ∀ y : {y : X // p y = x}, cycleComponent X y.val ⟶ cycleComponent Y x)
    [∀ y, IsFinite (π y)] [∀ y, IsDominant (π y)]
    (hπ : ∀ y, π y ≫ cycleComponentι Y x = cycleComponentι X y.val ≫ p) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian (cycleComponent Y x) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y x)
    letI : ∀ y : X, IsLocallyNoetherian (cycleComponent X y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
    (∑ y, X.ord (p.functionFieldMap s.val) y.val •
      AlgebraicCycle.map (π y) height height
        (AlgebraicCycle.div (Units.map (π y).functionFieldMap.hom.toMonoidHom t))) =
      ((p.toRationalMap.topologicalDegree : ℤ) * Y.ord s.val x) • AlgebraicCycle.div t := by
  classical
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyNoetherian (cycleComponent Y x) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y x)
  let : ∀ y : X, IsLocallyNoetherian (cycleComponent X y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
  let A := cycleComponent Y x
  let : A.Over (Spec (.of k)) := ⟨cycleComponentι Y x ≫ Y ↘ Spec (.of k)⟩
  let : LocallyOfFiniteType (A ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (cycleComponentι Y x ≫ Y ↘ Spec (.of k)))
  rw [← p.finsum_residueDegree_mul_ord_functionFieldMap hx s, finsum_eq_sum_of_fintype,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hd : (π y).toRationalMap.topologicalDegree = p.residueDegree y.val := by
    let B := cycleComponent X y.val
    have h := congrArg (fun f : B ⟶ Y => f.residueDegree (genericPoint B)) (hπ y)
    dsimp only at h
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion (cycleComponentι X y.val),
      Chow.cycleComponentι_genericPoint, one_mul, mul_one] at h
    refine Eq.trans ?_ h
    let : Algebra A.functionField B.functionField :=
      (Stacks.AlgebraicGeometry.functionFieldMap (π y)).toAlgebra
    refine Eq.trans ?_
      (Stacks.AlgebraicGeometry.residueDegree_genericPoint_eq_finrank_functionField (π y)).symm
    apply Scheme.RationalMap.topologicalDegree_eq_finrank
    rw [Scheme.Hom.functionFieldMap_toRationalMap]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkCongr_hom_stalkMap_genericPoint (π y))
  rw [Scheme.Hom.map_height_div_functionFieldMap (π y) k, hd, ← natCast_zsmul,
    ← mul_smul, mul_comm]

end HodgeAtoms
