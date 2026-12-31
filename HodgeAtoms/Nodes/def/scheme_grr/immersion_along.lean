module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.specialization
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.completion
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.power_sum

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Riemann--Roch for a regular closed immersion `i : Z ⟶ X` of codimension `r`, along a test
map `g : V ⟶ X`, in each degree: with `Z_V = Z ×_X V`,
`ch(Lg^* i_* G) ∩ β = i_{V*} (ch(G|_{Z_V}) td(N|_{Z_V})⁻¹ ∩ i^! β)`. -/
@[blueprint "scheme_grr.immersion_along"]
theorem immersionAlong (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    [CompactSpace V]
    (N : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N]
    (eN : N ≅ dualSheaf (conormalModule i))
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj N)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj G)]
    (hG : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) :
    rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
        (perfectChernCharacterComponent C (g ≫ sX) (hG.derivedPullback g) p) β =
      if r ≤ p then
        rationalProperChowPushforward C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX)
          (f := pullback.snd i g) (by rw [← Category.assoc, ← pullback.condition, Category.assoc])
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p - r),
            rationalChowCap C (gysinSystemOfInvertible C) (pullback.fst i g ≫ i ≫ sX) q.1
              (chernCharacterOfFiniteLocallyFree C (pullback.fst i g ≫ i ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst i g)).obj G) q.1)
              (totalCap C (pullback.fst i g ≫ i ≫ sX) q.2
                (chernEval C (pullback.fst i g ≫ i ≫ sX)
                  ((Scheme.Modules.pullback (pullback.fst i g)).obj N)
                  ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r q.2))
                (regularGysinAlong C sX i hreg g β)))
      else 0 := by
  induction β using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]; split <;> simp
  | of k z =>
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]; split <;> simp
    | tmul a α =>
      let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
      let := hreg.isFiniteLocallyFreeOfRank_conormalModule
      let : CompactSpace Z := i.isClosedEmbedding.compactSpace
      let : CompactSpace ↥(pullback i g) := (pullback.snd i g).isClosedEmbedding.compactSpace
      let A := (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
      obtain ⟨c, hF, γ, hc, hp, hr⟩ := deformPowerSumCycle C sX i hreg g G hG p k α
      have h := zeroSectionCompletionCap C (i ≫ sX) (pullback.fst i g) A (r := r) N eN G p k a hF γ
      rw [powerSumPushforwardCap C sX i g hG p c hc, hp, h]
      split
      · simp only [regularGysinAlong_of_tmul, hr]
        rfl
      · exact map_zero _

end HodgeAtoms.SchemeGRR
