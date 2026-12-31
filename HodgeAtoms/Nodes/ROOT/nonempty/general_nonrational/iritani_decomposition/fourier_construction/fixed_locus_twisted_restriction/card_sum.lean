module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hpiece_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_orders
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option cleanup.letToHave false

local notation "Laur" => LaurentPolynomial ℂ
open Finset
/-- Sum the evaluations of ordered covers using the branch data indexed
only by stable arity-degree pairs. The coefficient counts the shape stabilizer. -/
theorem bigJFixed_card_sum (Y F : SmoothProjectiveComplexVariety)
    {m₀ s n : ℕ} (e : effectiveNumericalCurveClasses F.over.hom)
    (d₀ : effectiveNumericalCurveClasses Y.over.hom)
    (σ : Fin m₀ → Fin s) (d : Fin s → ↥(effectiveNumericalCurveClasses Y.over.hom))
    (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ #{a | σ a = u j} + 1) :
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let pack := fun j => (⟨(#{a | σ a = u j},d (u j)),stable j⟩ : Param)
    ∀ (U : Param → Type) [∀ p, Fintype (U p)] {M : Type} [AddCommMonoid M]
      (g₀ : ↥(representedStableMapNumericalFiber F e) → M)
      (g : ∀ p, U p → M)
      (β : ↥(representedStableMapNumericalFiber Y d₀) → M),
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, U (pack l))
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    let glue := fun t : T => g₀ t.1 + ∑ j, g _ (t.2 j)
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    (∀ i c t, piece i c t ≠ 0 → selected i c ∧ glue t = β i) →
    (∀ i c, selected i c → ∃ z : T, glue z = β i ∧
      ∀ t : T, glue t = β i →
        piece i c t = (Fintype.card {π // ok z t π} : ℚ) • fixed i c) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) =
      ∑ i, ∑ c, ∑ t, piece i c t := by
  intro Param pack U ft M inst g₀ g β
  let Data := Σ A : Type, Fintype A × (A → M)
  let B : Param → Data := fun p => ⟨U p, ft p, g p⟩
  let pad := fun (k : ℕ) (b : ↥(effectiveNumericalCurveClasses Y.over.hom)) =>
    if hs : b ≠ 0 ∨ 3 ≤ k + 1 then B ⟨(k,b),hs⟩ else (⟨Empty,inferInstance,Empty.elim⟩ : Data)
  let X := fun j => pad #{a | σ a = u j} (d (u j))
  have eq : (fun j => B (pack j)) = X := by
    funext j
    unfold X pad
    rw [dite_eq_left (stable j)]
  let Goal := fun (W : Fin n → Data) =>
    letI : ∀ l, Fintype (W l).1 := fun l => (W l).2.1
    let T := ↥(representedStableMapNumericalFiber F e) × (∀ l, (W l).1)
    let I := ↥(representedStableMapNumericalFiber Y d₀)
    let count := (Finset.univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    ∀ (C : I → Type) [∀ i, Fintype (C i)] (piece : ∀ i, C i → T → Laur)
      (selected : ∀ i, C i → Prop) (fixed : ∀ i, C i → Laur),
    let glue := fun t : T => g₀ t.1 + ∑ j, (W j).2.2 (t.2 j)
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    (∀ i c t, piece i c t ≠ 0 → selected i c ∧ glue t = β i) →
    (∀ i c, selected i c → ∃ z : T, glue z = β i ∧
      ∀ t : T, glue t = β i →
        piece i c t = (Fintype.card {π // ok z t π} : ℚ) • fixed i c) →
    (∑ i, ∑ c, if selected i c then (count : ℚ) • fixed i c else 0) =
      ∑ i, ∑ c, ∑ t, piece i c t
  change Goal (fun j => B (pack j))
  rw [eq]
  intro C fin piece selected fixed glue ok support charts
  let A₀ := fun k b => (pad k b).1
  let : ∀ k b, Fintype (A₀ k b) := fun k b => (pad k b).2.1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases sel : selected i c
  · obtain ⟨z, hz, hchart⟩ := charts i c sel
    have h := bigJFixed_tuple_orders σ d u free ↥(representedStableMapNumericalFiber F e) A₀ z
    let J := fun t => {π // ok z t π}
    let : ∀ t, Fintype (J t) := fun t => inferInstanceAs (Fintype {π // ok z t π})
    have hc : Fintype.card (Σ t, J t) = (Finset.univ.filter fun τ : Equiv.Perm (Fin s) => τ ∘ σ = σ ∧ d ∘ τ.symm = d).card := by
      refine Eq.trans ?_ (Eq.trans h.1 ?_)
      · have same {X : Type} (a b : Fintype X) : @Fintype.card X a = @Fintype.card X b := by
          rw [Subsingleton.elim a b]
        exact same _ _
      · apply congrArg Finset.card
        ext τ
        simp only [mem_filter,mem_univ,true_and]
    rw [ite_eq_left sel, ← hc, Fintype.card_sigma, Nat.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : glue t = β i
    · exact (hchart t ht).symm
    have empty : IsEmpty (J t) := ⟨fun π => ht ((h.2 g₀ (fun k b => (pad k b).2.2)
      t π.val π.property).trans hz)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_smul]
    exact Eq.symm (Classical.byContradiction fun hn => ht (support i c t hn).2)
  · rw [ite_eq_right sel]
    exact (Finset.sum_eq_zero fun t _ => Classical.byContradiction fun hn => sel (support i c t hn).1).symm
end HodgeAtoms
