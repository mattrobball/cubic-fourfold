module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_degree
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_length

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_restriction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_coefficient
public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open SchemeFundamentalCyclePreparation

/-- On a closed locus through a point of the second fibre, the strict
axis contribution from a fixed component is the product of its two
generic lengths and the degree of the finite map. -/
theorem regularSpecialization_strictAxisFibre (k : Type u) [Field k] {X Y A D : Scheme.{u}}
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
    {Z T : Scheme.{u}} (l : T ⟶ Y) [IsClosedImmersion l]
    (m : Z ⟶ X) [IsClosedImmersion m] (q : Z ⟶ T) [IsFinite q]
    (sq : IsPullback m q p l) (x : T) (hx0 : l x = cycleComponentι Y (i a) (j b))
    (hπ : ∀ y, π y ≫ cycleComponentι Y (i a) = cycleComponentι X y.val ≫ p) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian (cycleComponent Y (i a)) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (i a))
    letI : ∀ y : X, IsLocallyNoetherian (cycleComponent X y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
    (∑ y, X.ord (p.functionFieldMap s.val) y.val *
      ∑ z ∈ (q.finite_preimage_singleton x).toFinset,
      (AlgebraicCycle.map (cycleComponentι X y.val) height height
        (AlgebraicCycle.div (Units.map (π y).functionFieldMap.hom.toMonoidHom t))) (m z) * (q.residueDegree z : ℤ)) =
      (p.toRationalMap.topologicalDegree : ℤ) * genericComponentLengthCycle A a *
        genericComponentLengthCycle D b := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyNoetherian (cycleComponent Y (i a)) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (i a))
  let : ∀ y : X, IsLocallyNoetherian (cycleComponent X y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
  refine Eq.trans ?_ (strictAxis_coefficient k p i a ha hx j b hb hz s t r w hr hw hi hj π hπ)
  refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  let : X.Over (Spec (.of k)) := ⟨p ≫ Y ↘ Spec (.of k)⟩
  let : p.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (p ≫ Y ↘ Spec (.of k)))
  let v := cycleComponentι X y.val
  let u := cycleComponentι Y (i a)
  let : (cycleComponent X y.val).Over (Spec (.of k)) := ⟨v ≫ X ↘ Spec (.of k)⟩
  let : (cycleComponent Y (i a)).Over (Spec (.of k)) := ⟨u ≫ Y ↘ Spec (.of k)⟩
  let : v.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : u.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : (π y).IsOver (Spec (.of k)) := ⟨by
    change π y ≫ u ≫ Y ↘ Spec (.of k) = v ≫ p ≫ Y ↘ Spec (.of k)
    rw [← Category.assoc, show π y ≫ u = v ≫ p from hπ y, Category.assoc]⟩
  let : LocallyOfFiniteType (cycleComponent X y.val ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (v ≫ X ↘ Spec (.of k)))
  let : LocallyOfFiniteType (cycleComponent Y (i a) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (u ≫ Y ↘ Spec (.of k)))
  have changeMap : ∀ (f g : cycleComponent X y.val ⟶ Y) [QuasiCompact f] [QuasiCompact g],
      f = g → ∀ C : AlgebraicCycle (cycleComponent X y.val) ℤ,
        AlgebraicCycle.map f height height C = AlgebraicCycle.map g height height C := by
    rintro f g _ _ rfl C
    rfl
  rw [regularSpecialization_fibreRestriction k p l m q sq, hx0,
    ← AlgebraicCycle.map_height_comp k v p, changeMap (v ≫ p) (π y ≫ u) (hπ y).symm,
    AlgebraicCycle.map_height_comp k (π y) u,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion]

end HodgeAtoms.Stack
