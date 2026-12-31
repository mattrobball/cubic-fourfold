module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
import HodgeAtoms.Nodes.«def».chow.stacks_chow_bridge
import TauCeti.AlgebraicGeometry.Fibers.Dimension
public section

open AlgebraicGeometry Order CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Stacks 0EPH, coefficient formula.** The flat pullback of a principal divisor is the locally
finite sum, over the generic points of the source, of the multiplicity of the source component
times the pushforward of the divisor of the induced function on that component. -/
@[blueprint "flat_pullback_div_component_formula"]
theorem cyclesFlatPullback_div_component_formula (k : Type u) [Field k]
    {X W : Scheme.{u}} [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian W] [AlgebraicGeometry.IsIntegral W]
    (f : X ⟶ W) [f.IsOver (Spec (.of k))] [Flat f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f]
    [LocallyOfFiniteType f] {n : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (n + 1)) (φ : W.functionFieldˣ)
    {δ : cyclesOfDimension W n}
    (hδ : (δ : AlgebraicCycle W ℤ) = AlgebraicCycle.div φ)
    (hdom : ∀ η : {x : X // x ∈ genericPoints X},
      IsDominant (cycleComponentι X η.1 ≫ f)) (x : X) :
    (cyclesPullback k f r δ : AlgebraicCycle X ℤ) x =
      ∑ᶠ η : {y : X // y ∈ genericPoints X},
        (((Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat : ℤ) •
          (letI : IsLocallyNoetherian (cycleComponent X η.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X η.1);
           letI : IsDominant (cycleComponentι X η.1 ≫ f) := hdom η;
            AlgebraicCycle.map (cycleComponentι X η.1) height height
              (AlgebraicCycle.div (Units.map
                (Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom.toMonoidHom φ)))) x := by
  have hf_dim : ∀ s : W, Nonempty (f.fiber s) →
      ∀ Z ∈ irreducibleComponents (f.fiber s), topologicalKrullDim Z = (r : WithBot ℕ∞) :=
    fun s _ => TauCeti.isPureDimensional_iff.mp (PureRelativeDimension.isPureDimensional_fiber f s)
  have hfib_dim : ∀ (a : X) (m : ℕ), height (f.base a) = (m : ℕ∞) →
      f.IsFiberGenericPoint a → height a = ((m + r : ℕ) : ℕ∞) := by
    intro a m hm hgen
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint k f r hgen, hm]
    norm_cast
  have hInt : ∀ η : X, AlgebraicGeometry.IsIntegral
      (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η}, isClosed_closure⟩).subscheme :=
    fun η => inferInstanceAs (AlgebraicGeometry.IsIntegral (cycleComponent X η))
  have hgen : ∀ η : {y : X // y ∈ genericPoints X},
      haveI := hInt η.1
      ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι ≫ f).base
        (genericPoint (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subscheme) =
        genericPoint W := by
    intro η
    have : IsDominant (cycleComponentι X η.1 ≫ f) := hdom η
    exact (cycleComponentι X η.1 ≫ f).genericPoint_eq_of_isDominant
  have hbridge := StacksBridge.stacks_flatPullback_principalDivisor_eq_sum_components k
    (X ↘ Spec (.of k)) (W ↘ Spec (.of k)) f HomIsOver.comp_over r hf_dim hfib_dim
    (mem_pointsOfDimension.mp hW) hInt hdom hgen (φ : W.functionField) φ.ne_zero x
  rw [cyclesPullback_apply, hδ, AlgebraicCycle.div_apply, hbridge]
  refine finsum_congr fun η => ?_
  have : IsLocallyNoetherian (cycleComponent X η.1) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X η.1)
  have : IsLocallyNoetherian
      (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subscheme :=
    this
  have : IsDominant (cycleComponentι X η.1 ≫ f) := hdom η
  have hsmul :
      ((((Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat : ℤ) •
        AlgebraicCycle.map (cycleComponentι X η.1) height height
          (AlgebraicCycle.div (Units.map
            (Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom.toMonoidHom φ))) :
        AlgebraicCycle X ℤ) x =
      ((Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat : ℤ) *
        (AlgebraicCycle.map (cycleComponentι X η.1) height height
          (AlgebraicCycle.div (Units.map
            (Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom.toMonoidHom φ))) x := rfl
  rw [hsmul]
  apply congrArg (((Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat : ℤ) * ·)
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff]
  refine finsum_mem_congr rfl fun z _ => ?_
  have hdiv :
      (AlgebraicCycle.div (Units.map
        (Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom.toMonoidHom φ)) z =
      (cycleComponent X η.1).ord
        ((Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom (φ : W.functionField)) z :=
    AlgebraicCycle.div_apply _ z
  rw [hdiv]
  congr 1
  by_cases hht : height (α := cycleComponent X η.1) z = height ((cycleComponentι X η.1) z)
  · have hht' : height z = height
        ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι z) := hht
    simp only [hht, hht', ↓reduceIte]
    rfl
  · have hht' : ¬ height z = height
        ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι z) := hht
    simp only [hht, hht', ↓reduceIte, Nat.cast_zero]

end HodgeAtoms.Chow
