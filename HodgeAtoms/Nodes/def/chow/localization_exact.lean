module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Localization
import HodgeAtoms.Nodes.«def».chow.ratequiv_lift
import HodgeAtoms.Nodes.«def».chow.ratequiv_restrict

/-!
# The localization sequence of Chow groups (Stacks 02RX)

Let `k` be a field, `X` a scheme locally of finite type over `k`, `i : Z ⟶ X` a closed immersion and
`j : U ⟶ X` an open immersion over `k` whose image is the complement of the image of `i`. Then the
sequence `CH_n(Z) → CH_n(X) → CH_n(U) → 0` of pushforward along `i` and restriction along `j` is
exact ([Stacks, Lemma 42.19.3](https://stacks.math.columbia.edu/tag/02RX); Fulton, *Intersection
Theory*, Proposition 1.8), on Tau Ceti's Chow groups.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/LocalizationSequence.lean
(`Stacks.Chow.exact_chowPushforward_chowGroupOpensRestrict`,
`Stacks.Chow.surjective_chowGroupOpensRestrictOfIsOpenImmersion`), Apache-2.0. Modified: restated
on Tau Ceti's Chow carrier.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow.ChowGroup

/-- **The localization sequence (Stacks 02RX).** Over a field `k`, for a closed immersion
`i : Z ⟶ X` and an open immersion `j : U ⟶ X` over `k` with `i(Z)` the complement of `j(U)`, the
sequence `CH_n(Z) → CH_n(X) → CH_n(U) → 0` of pushforward along `i` and restriction along `j` is
exact. -/
@[blueprint "def.chow.localization_exact"]
theorem exact_pushforward_restrict (k : Type u) [Field k] {X U Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U] [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (hij : Set.range i = (Set.range j)ᶜ) {n : ℤ} :
    Function.Exact (ChowGroup.pushforward i (k := n))
        (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n)) ∧
      Function.Surjective (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (n := n)) := by
  have hres (α : cyclesOfDimension X n) :
      TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict k j (cycleClass α) =
        cycleClass (cyclesRestrict k j α) :=
    ChowGroup.restrict_cycleClass _ _ α
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := cycleClass_surjective y
    rw [hres, cycleClass_eq_zero_iff]
    constructor
    · intro hα
      obtain ⟨γ, hγ, hγα⟩ := exists_mem_ratEquiv_cyclesRestrict_eq k j hα
      have hker : α - γ ∈ (cyclesRestrict k j (n := n)).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hγα, sub_self]
      rw [← range_cyclesPushforward_eq_ker_cyclesRestrict k i j hij] at hker
      obtain ⟨δ, hδ⟩ := hker
      refine ⟨cycleClass δ, ?_⟩
      rw [ChowGroup.pushforward_cycleClass, hδ, cycleClass_eq_cycleClass_iff, sub_sub_cancel_left,
        neg_mem_iff]
      exact hγ
    · rintro ⟨x, hx⟩
      obtain ⟨δ, rfl⟩ := cycleClass_surjective x
      rw [ChowGroup.pushforward_cycleClass, cycleClass_eq_cycleClass_iff] at hx
      have hker : cyclesPushforward i δ ∈ (cyclesRestrict k j (n := n)).ker := by
        rw [← range_cyclesPushforward_eq_ker_cyclesRestrict k i j hij]
        exact ⟨δ, rfl⟩
      have h := cyclesRestrict_mem_ratEquiv k j hx
      rw [map_sub, AddMonoidHom.mem_ker.mp hker, zero_sub, neg_mem_iff] at h
      exact h
  · obtain ⟨β, rfl⟩ := cycleClass_surjective y
    obtain ⟨α, hα⟩ := cyclesRestrict_surjective k j β
    exact ⟨cycleClass α, by rw [hres, hα]⟩

end HodgeAtoms.Chow.ChowGroup
