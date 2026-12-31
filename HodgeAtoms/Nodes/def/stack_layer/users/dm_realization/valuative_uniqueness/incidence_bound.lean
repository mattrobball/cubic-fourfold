module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# Incidence bound for a geometric prestable curve

At most two irreducible components of a prestable curve over a separably closed
field pass through any point, and at most one if the point is smooth. Each
component through `x` is assigned a point of the blowup along the singular
locus lying over `x`; distinct components get distinct points because the
blowup components are open and disjoint.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Let `K` be a separably closed field, `X` a prestable curve over `Spec K`, and
`x : X`. At most two irreducible components of `X` contain `x`, and at most one
does if `x` lies in the smooth locus. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.incidence_bound"]
theorem card_irreducibleComponents_through_le
    (K : Type u) [Field K] [IsSepClosed K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [PrestableFamily (X ↘ Spec (.of K))] {x : X} :
    Nat.card {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} ≤ 2 ∧
      (x ∈ (X ↘ Spec (.of K)).smoothLocus →
        Nat.card {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} ≤ 1) := by
  classical
  set ν := (X.singularLocus K).blowupToBase with hνdef
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    (inferInstance : PrestableFamily (X ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
  haveI : IsFinite ν := X.isFinite_blowupToBase_singularLocus hnodal
  have hsurj : Surjective ν := X.surjective_blowupToBase_singularLocus hnodal
  have hclosed : IsClosedMap (⇑ν) := ν.isClosedMap
  have hνcont : Continuous (⇑ν) := ν.continuous
  -- Openness of the chosen blowup components.
  have hVopen_of_mem : ∀ {V : Set (X.singularLocus K).blowup},
      V ∈ irreducibleComponents (X.singularLocus K).blowup → IsOpen V := by
    intro V hV
    have h := (X.blowupComponent ⟨V, hV⟩).2
    have hcoe : (X.blowupComponent ⟨V, hV⟩).carrier = V :=
      X.coe_blowupComponent ⟨V, hV⟩
    rw [hcoe] at h
    exact h
  -- For each component `E` through `x`, a blowup component `V` mapping onto `E`
  -- and a point `b ∈ V` over `x`.
  have key : ∀ E : {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E},
      ∃ V : Set (X.singularLocus K).blowup, ∃ b : (X.singularLocus K).blowup,
        V ∈ irreducibleComponents (X.singularLocus K).blowup ∧ b ∈ V ∧ ν b = x ∧
          ν '' V = E.1 := by
    intro E
    have hEirr : IsIrreducible E.1 := E.2.1.1
    have hηgen : IsGenericPoint hEirr.genericPoint E.1 :=
      hEirr.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ E.2.1)
    obtain ⟨ξ, hξ⟩ := hsurj.surj hEirr.genericPoint
    have hW0E : ν '' closure {ξ} = E.1 := by
      apply Set.Subset.antisymm
      · calc ν '' closure {ξ} ⊆ closure (ν '' {ξ}) :=
              image_closure_subset_closure_image hνcont
          _ = closure {hEirr.genericPoint} := by simp [hξ]
          _ = E.1 := hηgen.def
      · rw [← hηgen.def]
        refine closure_minimal ?_ (hclosed _ isClosed_closure)
        rw [Set.singleton_subset_iff]
        exact ⟨ξ, subset_closure (Set.mem_singleton ξ), hξ⟩
    obtain ⟨b, hbW, hbν⟩ : ∃ b ∈ closure {ξ}, ν b = x := by
      have hximg : x ∈ ν '' closure {ξ} := by
        rw [hW0E]
        exact E.2.2
      exact hximg
    refine ⟨irreducibleComponent b, b, irreducibleComponent_mem_irreducibleComponents b,
      mem_irreducibleComponent, hbν, ?_⟩
    have hVopen : IsOpen (irreducibleComponent b) :=
      hVopen_of_mem (irreducibleComponent_mem_irreducibleComponents b)
    have hξV : ξ ∈ irreducibleComponent b := by
      by_contra hnot
      have hle : closure {ξ} ⊆ (irreducibleComponent b)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr hVopen)
      exact hle hbW mem_irreducibleComponent
    have hWV : closure {ξ} ⊆ irreducibleComponent b :=
      closure_minimal (Set.singleton_subset_iff.mpr hξV)
        (isClosed_of_mem_irreducibleComponents _ (irreducibleComponent_mem_irreducibleComponents b))
    have hEsub : E.1 ⊆ ν '' irreducibleComponent b := by
      rw [← hW0E]
      exact Set.image_mono hWV
    have hirrimg : IsIrreducible (ν '' irreducibleComponent b) :=
      (irreducibleComponent_mem_irreducibleComponents b).1.image _ hνcont.continuousOn
    exact Set.Subset.antisymm (E.2.1.2 hirrimg hEsub) hEsub
  choose V b hV hbV hbν hνV using key
  -- The assignment `E ↦ b` lands in the fibre of `ν` over `x` and is injective.
  set F : {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} → ↥(ν ⁻¹' {x}) :=
    fun E => ⟨b E, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hbν E))⟩ with hFdef
  have hFinj : Function.Injective F := by
    intro E₁ E₂ hF
    have hb : b E₁ = b E₂ := congrArg Subtype.val hF
    have hVV : V E₁ = V E₂ := by
      refine Stacks.AlgebraicGeometry.component_eq_of_open_irreducible_nhd (V E₁) (V E₂) (hV E₁) (hV E₂) (V E₁)
        (hVopen_of_mem (hV E₁)) (hV E₁).1 ⟨b E₁, hbV E₁, hbV E₁⟩ ⟨b E₁, ?_, hbV E₁⟩
      rw [hb]
      exact hbV E₂
    apply Subtype.ext
    show E₁.1 = E₂.1
    rw [← hνV E₁, ← hνV E₂, hVV]
  -- Over a smooth point the fibre is a singleton, so the subtype is a subsingleton.
  have hbound_smooth : x ∈ (X ↘ Spec (.of K)).smoothLocus →
      Nat.card {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} ≤ 1 := by
    intro hx
    have h1 : Nat.card ↥(ν ⁻¹' {x}) = 1 :=
      X.natCard_preimage_blowupToBase_singularLocus_eq_one_of_mem_smoothLocus hx
    haveI : Subsingleton ↥(ν ⁻¹' {x}) := (Nat.card_eq_one_iff_unique.mp h1).1
    haveI : Subsingleton {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} :=
      ⟨fun E₁ E₂ => hFinj (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty {E : Set X // E ∈ irreducibleComponents X ∧ x ∈ E} with h | h
    · simp
    · rw [Nat.card_of_subsingleton (Nonempty.some h)]
  refine ⟨?_, hbound_smooth⟩
  by_cases hx : x ∈ (X ↘ Spec (.of K)).smoothLocus
  · exact le_trans (hbound_smooth hx) (by norm_num)
  · haveI : Finite ↥(ν ⁻¹' {x}) :=
      Finite.of_equiv (Fin 2) (X.branchPointEquiv ⟨x, hx⟩)
    have h2 : Nat.card ↥(ν ⁻¹' {x}) = 2 := by
      have h := Nat.card_congr (X.branchPointEquiv ⟨x, hx⟩)
      simpa using h.symm
    exact le_trans (Nat.card_le_card_of_injective F hFinj) (le_of_eq h2)

end HodgeAtoms.Stack
