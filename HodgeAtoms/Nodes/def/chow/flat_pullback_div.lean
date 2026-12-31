module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_component_dominates
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_component_dimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_components_locally_finite
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_component_formula
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_power_smul
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.Chow.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

/-!
# Flat pullback of a principal divisor is rationally equivalent to zero (Stacks 02S1, core case)

Let `W` be an integral scheme locally of finite type over a field `k`, of dimension `n + 1`, `φ` a
nonzero rational function on `W`, and `f : X ⟶ W` flat of pure relative dimension `r` over `k`.
Then the flat pullback `f^* div(φ)` is an `(n + r)`-cycle on `X` rationally equivalent to zero.
This is the case of Stacks 02S1 where the rational equivalence on the target is a single principal
divisor on the whole (integral) target; Stacks proves it from Stacks 0EPH, which writes
`f^* div(φ)` as `Σ_j m_j (i_j)_* div_{X_j}(φ ∘ f)` over the irreducible components `X_j` of `X`.

Statement after AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/FlatPullbackPrincipalDivisorEquivalence.lean
(`Stacks.Chow.isRationallyEquivalentToZero_of_coe_eq_flatPullback_principalDivisorCycle`),
Apache-2.0. Modified: restated on TauCeti's Chow carrier over a field.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

variable (k : Type u) [Field k] {X W : Scheme.{u}} [X.Over (Spec (.of k))]
  [W.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (W ↘ Spec (.of k))]

/-- **Stacks 02S1, the case of a principal divisor on an integral target.** Let `W` be integral,
locally of finite type over a field `k`, with generic point of dimension `n + 1`, let `φ` be a
nonzero rational function on `W`, and `f : X ⟶ W` flat of pure relative dimension `r` over `k`.
If the `n`-cycle `δ` on `W` is the principal divisor `div φ`, then its flat pullback `f^* δ` is
rationally equivalent to zero on `X`. -/
@[blueprint "def.chow.flat_pullback_div"]
theorem cyclesFlatPullback_div_mem_ratEquiv [AlgebraicGeometry.IsIntegral W] (f : X ⟶ W) [f.IsOver (Spec (.of k))]
    [Flat f] (r : ℕ) [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] {n : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (n + 1)) (φ : W.functionFieldˣ)
    {δ : cyclesOfDimension W n}
    (hδ : haveI : IsLocallyNoetherian W :=
      LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
      (δ : AlgebraicCycle W ℤ) = AlgebraicCycle.div φ) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    cyclesPullback k f r δ ∈ RatEquiv X (n + r) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  have hcomp : LocallyOfFiniteType (f ≫ W ↘ Spec (.of k)) := by
    rw [comp_over]
    infer_instance
  letI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (W ↘ Spec (.of k))
  let ηs := {η : X // η ∈ genericPoints X}
  let multiplicity (η : ηs) : ℕ :=
    (Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat
  have hdom (η : ηs) : IsDominant (cycleComponentι X η.1 ≫ f) :=
    cycleComponentι_comp_flat_isDominant f η
  have hdim (η : ηs) :
      genericPoint (cycleComponent X η.1) ∈
        pointsOfDimension (cycleComponent X η.1) (n + r + 1) :=
    cycleComponent_genericPoint_mem_pointsOfDimension k f r hW η
  have hlf : LocallyFinite fun η : ηs => Set.range (cycleComponentι X η.1) :=
    locallyFinite_cycleComponentι_genericPoints X
  let induced (η : ηs) : (cycleComponent X η.1).functionFieldˣ := by
    letI : IsDominant (cycleComponentι X η.1 ≫ f) := hdom η
    exact Units.map (Scheme.Hom.functionFieldMap (cycleComponentι X η.1 ≫ f)).hom.toMonoidHom φ
  let componentDiv (η : ηs) : AlgebraicCycle (cycleComponent X η.1) ℤ := by
    letI : IsLocallyNoetherian (cycleComponent X η.1) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X η.1)
    exact AlgebraicCycle.div (induced η)
  let F : RatEquivFamily X (n + r) := {
    ι := ηs
    W η := cycleComponent X η.1
    i η := cycleComponentι X η.1
    genericPoint_mem η := hdim η
    r η := induced η ^ multiplicity η
    locallyFinite := hlf }
  have hformula (x : X) :=
    cyclesFlatPullback_div_component_formula k f r hW φ hδ hdom x
  have hterm (η : F.ι) :
      F.component η = (multiplicity η : ℤ) •
          AlgebraicCycle.map (cycleComponentι X η.1) height height
            (componentDiv η) := by
    letI : IsLocallyNoetherian (cycleComponent X η.1) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X η.1)
    rw [RatEquivFamily.component_def]
    dsimp [F]
    change AlgebraicCycle.map (cycleComponentι X η.1) height height
        (AlgebraicCycle.div (induced η ^ multiplicity η)) = _
    exact cyclesPushforward_div_pow_smul (cycleComponentι X η.1)
      (induced η) (multiplicity η)
  apply mem_ratEquiv_iff.mpr
  refine ⟨F, ?_⟩
  ext x
  rw [RatEquivFamily.cycle_apply]
  calc
    (∑ᶠ η, F.component η x) =
        ∑ᶠ η, ((multiplicity η : ℤ) •
            AlgebraicCycle.map (cycleComponentι X η.1) height height
              (componentDiv η)) x := by
      exact finsum_congr fun η ↦ congrArg (fun c : AlgebraicCycle X ℤ => c x) (hterm η)
    _ = (cyclesPullback k f r δ : AlgebraicCycle X ℤ) x := (hformula x).symm

end HodgeAtoms.Chow
