module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import HodgeAtoms.Nodes.«def».scheme_grr.node_recursion
import HodgeAtoms.Nodes.«def».scheme_grr.recursion_product
import HodgeAtoms.Nodes.«def».scheme_grr.rank_two
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes
import HodgeAtoms.Nodes.«def».scheme_grr.character_iso
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The Todd class of an extension of two line bundles, inverted, is the node polynomial. -/
@[blueprint "scheme_grr.node_normal_todd"]
theorem totalCap_inv_todd_extension (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [IsFiniteLocallyFree.{u, u, u} S.X₁] [IsFiniteLocallyFree.{u, u, u} S.X₂]
    [IsFiniteLocallyFree.{u, u, u} S.X₃] [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1]
    [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1] (k : ℕ) :
    totalCap C sX k (chernEval C sX S.X₂
        ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence 2 k)) =
      nodeChern (lineCap C sX S.X₁) (lineCap C sX S.X₃) (k + 2) := by
  rw [totalCap_chernEval_extension C sX S hS, nodeChern_add_two,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i + (k - i) = k := by have := Finset.mem_range.mp hi; omega
  rw [coeff_inv_todd, coeff_inv_todd, div_mul_div_comm, ← pow_add, hik]

/-- The Chern character of the structure sheaf of a regularly embedded locus of codimension two
whose normal bundle is an extension of two line bundles, along a test map. -/
@[blueprint "scheme_grr.node_character"]
theorem nodeCharacter (C : ChowSituation.{u}) {Z X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i]
    (hreg : IsRegularClosedImmersionOfCodim i 2) (g : Y ⟶ X) [LocallyOfFiniteType g]
    [CompactSpace Y] (S : ShortComplex Z.Modules) (hS : S.ShortExact)
    (eN : S.X₂ ≅ dualSheaf (conormalModule i))
    [IsFiniteLocallyFree.{u, u, u} S.X₁] [IsFiniteLocallyFree.{u, u, u} S.X₃]
    [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1] [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₁)]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₃)]
    (hQ : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj
        (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)))) (p : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
        (perfectChernCharacterComponent C (g ≫ sX) (hQ.derivedPullback g) p) =
      rationalProperChowPushforward C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX)
          (f := pullback.snd i g)
          (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) ∘ₗ
        nodeChern
          (lineCap C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₁))
          (lineCap C (pullback.fst i g ≫ i ≫ sX)
            ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₃)) p ∘ₗ
        regularGysinAlong C sX i hreg g := by
  let f := pullback.fst i g
  let O : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have hOr : IsFiniteLocallyFreeOfRank.{u, u, u} O 1 :=
    Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit Z
  have hO : IsFiniteLocallyFree.{u, u, u} O :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have hO' := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f O hO
  have hU : IsFiniteLocallyFree.{u, u, u}
      (SheafOfModules.unit (pullback i g).ringCatSheaf : (pullback i g).Modules) :=
    have := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit (pullback i g)
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have h2 : IsFiniteLocallyFree.{u, u, u} S.X₂ :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFree_of_shortExact S hS inferInstance inferInstance
  have h2' := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f _ h2
  let S' : ShortComplex (pullback i g).Modules := S.map (Scheme.Modules.pullback f)
  have hS' : S'.ShortExact :=
    Stacks.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree f S hS
  have t1 : IsFiniteLocallyFree.{u, u, u} S'.X₁ := ‹IsFiniteLocallyFree.{u, u, u}
    ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₁)›
  have t2 : IsFiniteLocallyFree.{u, u, u} S'.X₂ := h2'
  have t3 : IsFiniteLocallyFree.{u, u, u} S'.X₃ := ‹IsFiniteLocallyFree.{u, u, u}
    ((Scheme.Modules.pullback (pullback.fst i g)).obj S.X₃)›
  have r1 : IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₁ 1 :=
    isFiniteLocallyFreeOfRank_pullback_obj f S.X₁ 1
  have r3 : IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₃ 1 :=
    isFiniteLocallyFreeOfRank_pullback_obj f S.X₃ 1
  refine LinearMap.ext fun β => ?_
  refine (immersionAlong C sX i hreg g S.X₂ eN O hQ p β).trans ?_
  rcases p with _ | _ | k
  · rw [nodeChern_zero, LinearMap.zero_comp, LinearMap.comp_zero]; rfl
  · rw [nodeChern_one, LinearMap.zero_comp, LinearMap.comp_zero]; rfl
  · rw [ite_eq_left (by omega : 2 ≤ k + 2), LinearMap.comp_apply, LinearMap.comp_apply]
    refine congrArg _ ?_
    have hc : ∀ a : ℕ, rationalChowCap C (gysinSystemOfInvertible C) (f ≫ i ≫ sX) a
        (chernCharacterOfFiniteLocallyFree C (f ≫ i ≫ sX)
          ((Scheme.Modules.pullback f).obj O) a) = if a = 0 then 1 else 0 := fun a =>
      (congrArg (rationalChowCap C (gysinSystemOfInvertible C) (f ≫ i ≫ sX) a)
        (chernCharacter_iso C (f ≫ i ≫ sX) _ _
          (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f) a)).trans
        (chernCharacter_unit C (f ≫ i ≫ sX) a)
    rw [show k + 1 + 1 - 2 = k from by omega, Finset.sum_eq_single (0, k)]
    · refine (LinearMap.congr_fun (hc 0) _).trans ?_
      rw [ite_eq_left rfl]
      exact LinearMap.congr_fun (totalCap_inv_todd_extension C (f ≫ i ≫ sX) S' hS' k) _
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ 0 := by
        rintro rfl
        exact hne (by rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add] at hab; rw [← hab])
      refine (LinearMap.congr_fun (hc a) _).trans ?_
      rw [ite_eq_right ha]
      rfl
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)) h

end HodgeAtoms.SchemeGRR
