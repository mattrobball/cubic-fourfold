module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_degree
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_length

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

open SchemeFundamentalCyclePreparation

/-- The weighted contribution from all branches above one strict axis
component at a point of the second fibre, including both multiplicities. -/
theorem strictAxis_coefficient (k : Type u) [Field k] {X Y A D : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian A] [IsLocallyNoetherian D]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p]
    (i : A ⟶ Y) [IsClosedImmersion i] (a : A) (ha : a ∈ genericPoints A)
    (hx : coheight (i a) = 1)
    (j : D ⟶ cycleComponent Y (i a)) [IsClosedImmersion j]
    (b : D) (hb : b ∈ genericPoints D) (hz : coheight (j b) = 1)
    (s : Y.functionFieldˣ) (t : (cycleComponent Y (i a)).functionFieldˣ)
    (r : Y.presheaf.stalk (i a)) (w : (cycleComponent Y (i a)).presheaf.stalk (j b))
    (hr : algebraMap _ Y.functionField r = s.val)
    (hw : algebraMap _ (cycleComponent Y (i a)).functionField w = t.val)
    (hi : RingHom.ker (i.stalkMap a).hom = Ideal.span {r})
    (hj : RingHom.ker (j.stalkMap b).hom = Ideal.span {w})
    [Fintype {y : X // p y = (i a)}]
    (π : ∀ y : {y : X // p y = (i a)}, cycleComponent X y.val ⟶ cycleComponent Y (i a))
    [∀ y, IsFinite (π y)] [∀ y, IsDominant (π y)]
    (hπ : ∀ y, π y ≫ cycleComponentι Y (i a) = cycleComponentι X y.val ≫ p) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian (cycleComponent Y (i a)) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (i a))
    letI : ∀ y : X, IsLocallyNoetherian (cycleComponent X y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
    (∑ y, X.ord (p.functionFieldMap s.val) y.val *
      (AlgebraicCycle.map (π y) height height
        (AlgebraicCycle.div (Units.map (π y).functionFieldMap.hom.toMonoidHom t))) (j b)) =
      (p.toRationalMap.topologicalDegree : ℤ) * genericComponentLengthCycle A a *
        genericComponentLengthCycle D b := by
  classical
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let : IsLocallyNoetherian (cycleComponent Y (i a)) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (i a))
  have hr0 : r ≠ 0 := fun h => s.ne_zero (hr.symm.trans (by rw [h, map_zero]))
  have hw0 : w ≠ 0 := fun h => t.ne_zero (hw.symm.trans (by rw [h, map_zero]))
  have h := congrArg (fun C : AlgebraicCycle (cycleComponent Y (i a)) ℤ => C (j b)) (strictAxis_pushforward k p (i a) hx s t π hπ)
  simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, zsmul_eq_mul, AlgebraicCycle.div_apply] at h
  rw [← ord_eq_length_zero_fibre i a ha hx r hr0 hi,
    ← ord_eq_length_zero_fibre j b hb hz w hw0 hj, hr, hw]
  exact h

end HodgeAtoms
