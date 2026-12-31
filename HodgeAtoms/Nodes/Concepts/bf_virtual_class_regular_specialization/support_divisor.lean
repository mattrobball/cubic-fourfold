module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_branch.api
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import StacksFrontier.Topology.Sober.Generization
import TauCeti.Algebra.BigOperators.Finprod
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentIndexDimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology Order
open _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Reindex the sum of local orders as a coefficient of the component divisors
pushed along a closed immersion. Components missing the point contribute zero. -/
theorem regularSpecialization_supportOrder {V U : Scheme.{u}} [IsLocallyNoetherian V]
    (i : V ⟶ U) [IsClosedImmersion i] (z : V)
    (v : ∀ y : V, (cycleComponent V y).functionField)
    (s : ∀ y : genericPoints V, (cycleComponent V y.val).functionFieldˣ)
    (hs : ∀ y, v y.val = (s y).val) :
    letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
    (∑ᶠ P : minimalPrimes (V.presheaf.stalk z),
      let q : PrimeSpectrum (V.presheaf.stalk z) := ⟨P.val, P.property.1.1⟩
      let y := V.fromSpecStalk z q
      (cycleComponent V y).ord (v y) (Stacks.Chow.fromSpecStalkClosurePoint z q)) =
      ∑ᶠ y : genericPoints V, AlgebraicCycle.map (cycleComponentι V y.val ≫ i)
        height height (AlgebraicCycle.div (s y)) (i z) := by
  have : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
    fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
  let q := fun P : minimalPrimes (V.presheaf.stalk z) =>
    (⟨P.val, P.property.1.1⟩ : PrimeSpectrum (V.presheaf.stalk z))
  let j := fun P : minimalPrimes (V.presheaf.stalk z) =>
    (⟨V.fromSpecStalk z (q P),
      Stacks.Chow.mem_genericPoints_fromSpecStalk_of_mem_minimalPrimes z
        (q := q P) P.property⟩ : genericPoints V)
  have hj : Function.Injective j := by
    intro P Q h
    have hh : V.fromSpecStalk z (q P) = V.fromSpecStalk z (q Q) := congrArg (fun x : genericPoints V => x.val) h
    have hq : q P = q Q := (V.fromSpecStalk z).isEmbedding.injective hh
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal hq)
  refine Eq.trans ?_ (TauCeti.finsum_comp_eq_of_injective hj _ ?_)
  · apply finsum_congr
    intro P
    let w : cycleComponent V (j P).val := Stacks.Chow.fromSpecStalkClosurePoint z (q P)
    change (cycleComponent V (j P).val).ord (v (j P).val) w =
      AlgebraicCycle.map (cycleComponentι V (j P).val ≫ i) height height
        (AlgebraicCycle.div (s (j P))) ((cycleComponentι V (j P).val ≫ i) w)
    rw [hs, AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply]
  · intro y hy
    apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
    rintro ⟨w, hw⟩
    have hz : z ∈ Set.range (cycleComponentι V y.val) :=
      ⟨w, i.isClosedEmbedding.injective hw⟩
    rw [range_cycleComponentι] at hz
    obtain ⟨p, hp, hpy⟩ := (Stacks.Chow.bijOn_fromSpecStalk_minimalPrimes_bot z).surjOn
      (show y.val ∈ _ from ⟨specializes_iff_mem_closure.mpr hz,
        Stacks.TopologicalSpace.forall_specializes_eq_of_mem_genericPoints y.property⟩)
    exact hy ⟨⟨p.asIdeal, hp⟩, Subtype.ext hpy⟩

open Classical in
/-- Grouped functions on the generic components compute the chart order
whenever they agree with the prescribed generic evaluations. -/
theorem regularSpecialization_supportDivisor {X : StackInGroupoids.{u}} (ξ : StackPoints X)
    (f : (functionField X ξ)ˣ) {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (z : reducedClosedSubscheme (ordAtlasSupport ξ p)) (hz : Order.coheight z = 1) :
    let V := reducedClosedSubscheme (ordAtlasSupport ξ p)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ p)
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
    let val := fun y : V =>
      let C := cycleComponent V y
      let K := C.functionField
      let t := (p.app (.mk (op (Spec K)))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec K ⟶ U)) from
          ⟨⟨C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y ≫ i⟩⟩)
      let v : K :=
        if StackPoints.ofScheme p (i y) = ξ then
          if h : IsReduced (Spec K) ∧ ∀ a : Spec K, StackPoints.ofObj t a = ξ then
            (Scheme.ΓSpecIso K).hom (f.val.1 ⟨⟨Spec K, t⟩, h⟩)
          else 0
        else 1
      v
    letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
    ∀ s : ∀ y : genericPoints V, (cycleComponent V y.val).functionFieldˣ,
      (∀ y, val y.val = (s y).val) →
      ordAtlas p (i z) f.val = ∑ᶠ y : genericPoints V,
        AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
          (AlgebraicCycle.div (s y)) (i z) := by
  intro V i val s hs
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
  refine (regularSpecialization_atlasBranchSum ξ f p z hz).trans ?_
  refine Eq.trans ?_ (regularSpecialization_supportOrder i z val s hs)
  apply finsum_congr
  intro P
  dsimp only
  congr 1
  dsimp only [val, i, V]
  split_ifs <;> rfl

end HodgeAtoms.Stack
