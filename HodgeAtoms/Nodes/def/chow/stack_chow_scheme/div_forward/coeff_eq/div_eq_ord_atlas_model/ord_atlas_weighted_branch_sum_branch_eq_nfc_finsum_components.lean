module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaChart.MinimalPrimeOrder
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.StalkDimension
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentIndexDimension
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.MinimalPrimeOrderIntegralComponent

public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- At a codimension-one point, the orders of a fraction of nonzerodivisors
over the minimal primes sum to the orders of its restrictions to the reduced
irreducible components through the point. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum.branch_order_eq_normalization_fiber_coefficient.finsum_minimal_prime_eq_normalization_fiber_coefficient.components"]
theorem finsumMinimalPrimeOrd_eq_componentOrd {V : Scheme.{u}} [IsLocallyNoetherian V]
    (z : V) (hz : Order.coheight z = 1) (c d : nonZeroDivisors (V.presheaf.stalk z)) :
    letI : Ring.KrullDimLE 1 (V.presheaf.stalk z) :=
      Stacks.Chow.krullDimLE_one_stalk_of_coheight_eq_one hz
    let I := {q : Σ y : V, cycleComponent V y //
      closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z}
    let φ := fun (i : I) (a : V.presheaf.stalk z) =>
      ((algebraMap ((cycleComponent V i.val.1).presheaf.stalk i.val.2)
          (cycleComponent V i.val.1).functionField).comp
        ((cycleComponentι V i.val.1).stalkMap i.val.2).hom) (i.property.2.symm ▸ a)
    let f := IsLocalization.mk' (Localization (nonZeroDivisors (V.presheaf.stalk z))) c.val d
    have hf : IsUnit f := isUnit_of_mul_isUnit_left (y :=
      algebraMap (V.presheaf.stalk z) (Localization (nonZeroDivisors (V.presheaf.stalk z)))
        d.val) (by
          dsimp only [f]
          rw [IsLocalization.mk'_spec]
          exact IsLocalization.map_units _ c)
    ∃ v : ∀ i : I, (cycleComponent V i.val.1).functionField,
      (∀ i, v i ≠ 0 ∧ φ i c.val = v i * φ i d.val) ∧
      (∑ᶠ p : minimalPrimes (V.presheaf.stalk z), Stacks.Ring.minimalPrimeOrd p f hf) =
      ∑ᶠ i : I, @Scheme.ord (cycleComponent V i.val.1) _
        (LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V i.val.1))
        (v i) i.val.2 := by
  intro I φ f hf
  have : Ring.KrullDimLE 1 (V.presheaf.stalk z) :=
    Stacks.Chow.krullDimLE_one_stalk_of_coheight_eq_one hz
  -- Lift the generic point indexed by a minimal prime to a component with its point over z.
  let q : minimalPrimes (V.presheaf.stalk z) → PrimeSpectrum (V.presheaf.stalk z) :=
    fun p => ⟨p.val, p.property.1.1⟩
  let lift : minimalPrimes (V.presheaf.stalk z) → I := fun p =>
    ⟨⟨V.fromSpecStalk z (q p), Stacks.Chow.fromSpecStalkClosurePoint z (q p)⟩,
      Stacks.Chow.mem_genericPoints_fromSpecStalk_of_mem_minimalPrimes z
        (q := q p) p.property,
      Stacks.Chow.subschemeι_fromSpecStalkClosurePoint z (q p)⟩
  have hlift : Function.Bijective lift := by
    have hb := Stacks.Chow.bijOn_fromSpecStalk_minimalPrimes_bot z
    constructor
    · intro p r h
      have he : V.fromSpecStalk z (q p) = V.fromSpecStalk z (q r) :=
        congrArg (fun i : I => i.val.1) h
      have heq : q p = q r := hb.injOn (x₁ := q p) (x₂ := q r) p.property r.property he
      exact Subtype.ext (congrArg PrimeSpectrum.asIdeal heq)
    · rintro ⟨⟨y, w⟩, hy, hw⟩
      have hyz : y ⤳ z := by
        rw [specializes_iff_mem_closure, ← range_cycleComponentι V y]
        exact ⟨w, hw⟩
      have hgeneric : IsGenericPoint y (closure {y}) :=
        genericPoints.isGenericPoint (α := V) ⟨y, hy⟩
      have hmem : y ∈ {η : V | η ⤳ z ∧ ∀ η' : V, η' ⤳ η → η' = η} :=
        ⟨hyz, fun _ h => Stacks.Topology.eq_of_specializes_isGenericPoint hy hgeneric h⟩
      obtain ⟨r, hr, hry⟩ := hb.surjOn hmem
      subst y
      let p : minimalPrimes (V.presheaf.stalk z) := ⟨r.asIdeal, hr⟩
      have hw' : (lift p).val.2 = w :=
        (cycleComponentι V (V.fromSpecStalk z r)).isClosedEmbedding.injective
          ((lift p).property.2.trans hw.symm)
      exact ⟨p, Subtype.ext (congrArg
        (fun t : cycleComponent V (V.fromSpecStalk z r) =>
          (⟨V.fromSpecStalk z r, t⟩ : Σ y : V, cycleComponent V y)) hw')⟩
  let e := Equiv.ofBijective lift hlift
  -- Read the same unit in the fraction field of the quotient and in the function field.
  have hvalue : ∀ i : I, ∃ v : (cycleComponent V i.val.1).functionField,
      (v ≠ 0 ∧ φ i c.val = v * φ i d.val) ∧
      Stacks.Ring.minimalPrimeOrd (e.symm i) f hf =
        @Scheme.ord (cycleComponent V i.val.1) _
          (LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V i.val.1)) v i.val.2 := by
    intro i
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    have hC := Stacks.Chow.isIntegral_integralComponentAt (V.fromSpecStalk z (q p))
    let E := IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing (V.presheaf.stalk z ⧸ p.val))
      (L := ↥(Stacks.Chow.integralComponentAt (V.fromSpecStalk z (q p))).subscheme.functionField)
      (Stacks.Chow.quotStalkEquivClosureStalk z (q p))
    refine ⟨E (Stacks.Ring.minimalPrimeFractionMap p f), ⟨?_, ?_⟩, ?_⟩
    · exact ((hf.map (Stacks.Ring.minimalPrimeFractionMap p)).map E).ne_zero
    · let π := Ideal.Quotient.mk p.val
      let b : nonZeroDivisors (V.presheaf.stalk z ⧸ p.val) :=
        ⟨π d.val, Stacks.Ring.nonZeroDivisors_le_comap_quotient_minimalPrimes p d.property⟩
      have h := congrArg E (IsLocalization.mk'_spec
        (FractionRing (V.presheaf.stalk z ⧸ p.val)) (π c.val) b)
      dsimp only [E] at h
      rw [map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap] at h
      dsimp only [f]
      rw [Stacks.Ring.minimalPrimeFractionMap_mk'
        (K := Localization (nonZeroDivisors (V.presheaf.stalk z))) p c.val d]
      exact h.symm
    · exact Stacks.Chow.minimalPrimeOrd_eq_ord_integralComponentAt_of_ringKrullDim_stalk_eq_one
        (Stacks.Chow.ringKrullDim_stalk_eq_one_of_coheight_eq_one hz) p f hf
  obtain ⟨v, hv⟩ := Classical.skolem.mp hvalue
  refine ⟨v, fun i => (hv i).1, ?_⟩
  exact (finsum_comp_equiv e.symm
    (f := fun p => Stacks.Ring.minimalPrimeOrd p f hf)).symm.trans
      (finsum_congr fun i => (hv i).2)

end HodgeAtoms.Stack
