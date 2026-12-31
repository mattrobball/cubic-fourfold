module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_divisor

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical

/-- A sum of marked principal cycles on a disjoint union restricts to
the sum of the marked cycles in the chosen summand. -/
theorem regularSpecialization_sigmaSum {I : Type} [Fintype I]
    (U : I → Scheme.{0}) [∀ i, IsNoetherian (U i)]
    {H : Scheme.{0}} [IsNoetherian H] (k : ∀ i, U i ⟶ H)
    [∀ i, AlgebraicGeometry.IsClosedImmersion (k i)]
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (k i)) (Set.range (k j)))
    (S : ∀ i, Finset (U i)) (s : ∀ i (z : S i), ((U i).residueField z.val)ˣ) :
    ∀ (A : Set H) [Fintype A] (u : ∀ x : A, (H.residueField x.val)ˣ)
      (e : (Σ i, ↥(S i)) ≃ A)
      (he : ∀ i (z : S i), (e ⟨i,z⟩).val = k i z.val),
      (∀ i (z : S i), (k i).residueFieldMap z.val
        ((H.residueFieldCongr (he i z)).hom (u (e ⟨i,z⟩)).val) = (s i z).val) →
      letI : ∀ y : H, IsLocallyNoetherian (cycleComponent H y) :=
        fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι H y)
      ∀ i (x : U i),
        letI : ∀ y : U i, IsLocallyNoetherian (cycleComponent (U i) y) :=
          fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (U i) y)
        ∑ z : A, AlgebraicCycle.map (cycleComponentι H z.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom
            (u z))) (k i x) =
        ∑ z : S i, AlgebraicCycle.map (cycleComponentι (U i) z.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom
            (s i z))) x := by

  intro A fin u e he hu i x
  let : ∀ y : H, IsLocallyNoetherian (cycleComponent H y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι H y)
  let : ∀ j, ∀ y : U j, IsLocallyNoetherian (cycleComponent (U j) y) :=
    fun j y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι (U j) y)
  have aux (j : I) (z : S j) (y : H) (v : (H.residueField y)ˣ) (hy : y = k j z.val)
      (hv : (k j).residueFieldMap z.val ((H.residueFieldCongr hy).hom v.val) = (s j z).val) :
      AlgebraicCycle.map (cycleComponentι H y) height height
        (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv y).toMonoidHom v)) =
      AlgebraicCycle.map (k j) height height
        (AlgebraicCycle.map (cycleComponentι (U j) z.val) height height
          (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv z.val).toMonoidHom (s j z)))) := by
    subst y
    have h : (𝟙 (U j) : U j ⟶ U j).residueFieldMap z.val (s j z).val = (k j).residueFieldMap z.val v.val := by
      rw [Scheme.residueFieldMap_id]
      exact hv.symm
    have hcc : AlgebraicGeometry.IsClosedImmersion (cycleComponentι (U j) z.val) :=
      AlgebraicGeometry.instIsClosedImmersionCycleComponentι (U j) z.val
    have eq := @regularSpecialization_commonDivisor (U j) (U j) H _ _ (𝟙 (U j)) _ (k j) _ z.val
      (cycleComponentι (U j) z.val) hcc (Category.comp_id _) (s j z) v h
    exact eq.symm.trans (AlgebraicCycle.map_height_comp_of_isClosedImmersion (cycleComponentι (U j) z.val) (k j) _)
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Eq.trans (Finset.sum_eq_single i ?_ (fun h => (h (Finset.mem_univ _)).elim)) ?_
  · intro j _ hj
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [aux j z _ _ (he j z) (hu j z)]
    exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _
      (fun h => Set.disjoint_left.mp (disj j i hj) h ⟨x,rfl⟩)
  · exact Finset.sum_congr rfl fun z _ => by
      rw [aux i z _ _ (he i z) (hu i z), AlgebraicCycle.map_height_apply_of_isClosedImmersion]

end HodgeAtoms.Stack
