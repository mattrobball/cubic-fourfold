module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.OpenRestriction
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

/-!
# Flat pullback along an open immersion is restriction

Along an open immersion `j : U ⟶ X` over a field `k` (flat of relative dimension `0`), flat pullback
of cycles is TauCeti's restriction `Chow.cyclesRestrict k j`: the inverse image of the reduced
closure of a point `y` is the reduced closure of `y` in `U` when `y` lies in `U`, and empty
otherwise.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/Gysin42/FlatPullback.lean, Apache-2.0. Modified: restated
on TauCeti's Chow carrier.
-/

public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

open Classical in
/-- Along an open immersion `j : U ⟶ X` of locally Noetherian schemes, the coefficient at `u` of
the cycle `[j⁻¹(closure {y})]_m` of the inverse image of the reduced closure of a point `y` is `1`
when `j u = y` and `u` has dimension `m`, and `0` otherwise. -/
lemma closedSubschemeCycle_pullback_fst_cycleComponentι_apply {U X : Scheme.{u}}
    [IsLocallyNoetherian U] (j : U ⟶ X) [IsOpenImmersion j] (y : X) (m : ℤ) (u : U) :
    (closedSubschemeCycle (pullback.fst j (AlgebraicGeometry.cycleComponentι X y)) m :
      AlgebraicCycle U ℤ) u = if j u = y ∧ u ∈ pointsOfDimension U m then 1 else 0 := by
  set i := AlgebraicGeometry.cycleComponentι X y
  have hLN : IsLocallyNoetherian (pullback j i) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst j i)
  have hy : i (genericPoint (AlgebraicGeometry.cycleComponent X y)) = y :=
    cycleComponentι_genericPoint y
  by_cases hu : u ∈ Set.range (pullback.fst j i)
  · obtain ⟨p, rfl⟩ := hu
    have e1 : (closedSubschemeCycle (pullback.fst j i) m : AlgebraicCycle U ℤ)
        (pullback.fst j i p) = if p ∈ pointsOfDimension (pullback j i) m then
          SchemeFundamentalCyclePreparation.genericComponentLengthCycle (pullback j i) p
          else 0 := by
      rw [closedSubschemeCycle, cyclesPushforward_apply]
      rfl
    have hgen : p ∈ genericPoints ↥(pullback j i : Scheme.{u}) ↔ j (pullback.fst j i p) = y := by
      have hji : j (pullback.fst j i p) = i (pullback.snd j i p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      have hopen : Topology.IsOpenEmbedding (pullback.snd j i) :=
        (pullback.snd j i).isOpenEmbedding
      have h1 : p ∈ genericPoints ↥(pullback j i : Scheme.{u}) ↔
          pullback.snd j i p ∈ genericPoints (AlgebraicGeometry.cycleComponent X y) := by
        rw [TauCeti.mem_genericPoints_iff, TauCeti.mem_genericPoints_iff]
        constructor
        · intro h b hb
          obtain ⟨a, rfl⟩ : b ∈ Set.range (pullback.snd j i) :=
            hb.mem_open hopen.isOpen_range ⟨p, rfl⟩
          rw [h a (hopen.isInducing.specializes_iff.mp hb)]
        · intro h a ha
          exact hopen.injective (h _ (ha.map (pullback.snd j i).continuous))
      rw [h1, genericPoints_eq_singleton, Set.mem_singleton_iff, hji]
      constructor
      · rintro h; rw [h, hy]
      · intro h; exact i.isClosedEmbedding.injective (h.trans hy.symm)
    have hlen (hp : p ∈ genericPoints ↥(pullback j i : Scheme.{u})) :
        SchemeFundamentalCyclePreparation.genericComponentLengthCycle (pullback j i) p = 1 := by
      have : Nonempty ↥(pullback j i : Scheme.{u}) := ⟨p⟩
      have : IsIntegral (pullback j i : Scheme.{u}) :=
        isIntegral_of_isOpenImmersion (pullback.snd j i)
      have hpg : p = genericPoint ↥(pullback j i : Scheme.{u}) := by
        rw [genericPoints_eq_singleton] at hp; exact hp
      have hlen1 : Module.length (Scheme.functionField (pullback j i))
          (Scheme.functionField (pullback j i)) = 1 := by
        rw [Module.length_eq_one_iff]
        infer_instance
      have hlen2 : Module.length ((pullback j i : Scheme.{u}).presheaf.stalk p)
          ((pullback j i : Scheme.{u}).presheaf.stalk p) = 1 := by
        subst hpg; exact hlen1
      simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
      change (if h : p ∈ genericPoints ↥(pullback j i : Scheme.{u}) then
        ((Module.length ((pullback j i : Scheme.{u}).presheaf.stalk p)
          ((pullback j i : Scheme.{u}).presheaf.stalk p)).toNat : ℤ) else 0) = 1
      rw [dite_eq_left_of_eq_true (eq_true hp), hlen2]
      rfl
    have hlen0 (hp : p ∉ genericPoints ↥(pullback j i : Scheme.{u})) :
        SchemeFundamentalCyclePreparation.genericComponentLengthCycle (pullback j i) p = 0 := by
      simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
      simp [hp]
    have hdim : pullback.fst j i p ∈ pointsOfDimension U m ↔
        p ∈ pointsOfDimension (pullback j i) m := by
      simp only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height]
    rw [e1, hdim]
    by_cases hp : p ∈ genericPoints ↥(pullback j i : Scheme.{u})
    · simp [hlen hp, hgen.mp hp]
    · simp [hlen0 hp, ← hgen, hp]
  · have e0 : (closedSubschemeCycle (pullback.fst j i) m : AlgebraicCycle U ℤ) u = 0 := by
      rw [closedSubschemeCycle]
      exact cyclesPushforward_apply_of_notMem_range _ hu
    rw [e0]
    symm
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hu
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i) u
      (genericPoint _) (h.1.trans hy.symm)
    exact ⟨z, hz⟩

variable (k : Type u) [Field k] {X U : Scheme.{u}} [X.Over (Spec (.of k))]
  [U.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))]

/-- Flat pullback of cycles along an open immersion `j : U ⟶ X` over a field `k`, flat of relative
dimension `0`, is TauCeti's restriction of cycles `Chow.cyclesRestrict k j`. -/
@[blueprint "def.chow.flat_pullback_open_restrict"]
theorem cyclesFlatPullback_of_isOpenImmersion (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of k))] [TauCeti.AlgebraicGeometry.PureRelativeDimension 0 j] {n : ℤ}
    (α : cyclesOfDimension X n) :
    (cyclesPullback k j 0 α : AlgebraicCycle U ℤ) = (cyclesRestrict k j α : AlgebraicCycle U ℤ) := by
  classical
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of k))
  ext u
  rw [cyclesFlatPullback_apply, cyclesRestrict_apply]
  simp_rw [closedSubschemeCycle_pullback_fst_cycleComponentι_apply]
  rw [finsum_eq_single _ (j u) (fun y hy ↦ by simp [Ne.symm hy])]
  by_cases hu : u ∈ pointsOfDimension U (n + ((0 : ℕ) : ℤ))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hu⟩), mul_one]
  · have h0 : (α : AlgebraicCycle X ℤ) (j u) = 0 := by
      by_contra h
      apply hu
      have := mem_cyclesOfDimension_iff.mp α.2 h
      simpa [mem_pointsOfDimension, TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion k j] using this
    simp [h0]

end HodgeAtoms.Chow
